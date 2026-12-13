#!/usr/bin/env python3
"""Run paired Pi proof experiments and publish comparison-ready JSON."""

import argparse
from collections import Counter
from datetime import datetime, timezone
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import shlex
import shutil
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import uuid

from benchmark_inputs import load_tasks
from sandbox import DEFAULT_BASH_SECONDS, Docker
from tail_events import live_tail

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LAKE = ROOT / "smoke-tests"
ARTIFACTS = ROOT / "artifacts"
PRIVATE = ROOT / ".run-private"
MCP_TOOL = "mcp__theoremsearch__theorem_search"
PROFILE_TOOLS = {
    "bash-only": ["bash"],
    "theoremsearch": ["read", "bash", "edit", "write", "grep", "find", "ls", MCP_TOOL],
}
DEFAULT_PROMPT = HERE / "proof-prompt.md"
WORKSPACE_EXTENSION = HERE / "pi-workspace.ts"
NUMERICAL_IMAGE = "proof-harness:numerics-v1"
SYSTEM = "You are a Lean 4 theorem prover working in an isolated benchmark workspace."


def system_prompt(args):
    mode = "append" if args.profile == "theoremsearch" else "replace"
    text = (f"{SYSTEM} File and shell tools use Docker at /work, not the host cwd. "
            f"Each Bash command gets a fresh offline, non-root container and up to {args.bash_seconds} seconds. "
            "Keep work that must persist in /work rather than /tmp. Do not attempt to install packages.")
    if args.image == NUMERICAL_IMAGE:
        text += (" Python 3 has NumPy, SciPy, SymPy, mpmath, gmpy2 and python-flint (import flint; Arb ball arithmetic). "
                 "GCC, Clang, g++, gfortran, OpenBLAS/LAPACK and GMP/MPFR are installed. "
                 "Use exploratory computations to guide the proof; the final result must still be checked by Lean.")
    return {"mode": mode, "text": text}


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def save_json(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2, ensure_ascii=False, allow_nan=False) + "\n", encoding="utf-8")
    tmp.replace(path)


def publish(data):
    ARTIFACTS.mkdir(exist_ok=True)
    with (ARTIFACTS / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        directory = ARTIFACTS / data["run_id"]
        directory.mkdir(exist_ok=True)
        save_json(directory / "run.json", data)
        save_json(ARTIFACTS / "index.json", {"schema_version": 1, "runs": [
            p.relative_to(ARTIFACTS).as_posix() for p in sorted(ARTIFACTS.glob("*/run.json"), reverse=True)
        ]})


def toolchain_env():
    return {**os.environ, "ELAN_TOOLCHAIN": (ROOT / "lean-toolchain").read_text().strip(),
            "GIT_TERMINAL_PROMPT": "0", "MATHLIB_NO_CACHE_ON_UPDATE": "1"}


def build_numerical_image():
    subprocess.run(["docker", "build", "--tag", NUMERICAL_IMAGE, "--file", str(HERE / "Dockerfile"), str(HERE)], check=True)


def prepare(image, *, image_only=False):
    if image == NUMERICAL_IMAGE:
        build_numerical_image()
    else:
        subprocess.run(["docker", "pull", image], check=True)
    if image_only:
        return
    env = toolchain_env()
    local_pin = LAKE / "lean-toolchain"
    with local_pin.open("x") as pin:
        try:
            pin.write(env["ELAN_TOOLCHAIN"] + "\n")
            pin.flush()
            subprocess.run(["lake", "exe", "cache", "get", "Mathlib"], cwd=LAKE, env=env, check=True)
        finally:
            local_pin.unlink()


def mcp_config():
    entry = json.loads((ROOT / ".pi/mcp.json").read_bytes())["mcpServers"]["theoremsearch"]
    if entry.get("url") != "https://api.theoremsearch.com/mcp":
        raise RuntimeError("Expected the public TheoremSearch endpoint in .pi/mcp.json.")
    return {"autoEnableCodemode": False, "mcpServers": {"theoremsearch": {
        "url": entry["url"], "exposure": "hidden", "toolExposure": {"theorem_search": "direct"},
    }}}


def setup_agent(agent, user_agent, shell, use_search):
    agent.mkdir(mode=0o700)
    for name in ("auth.json", "models.json"):
        if (user_agent / name).is_file():
            (agent / name).symlink_to((user_agent / name).resolve())
    # Deliberately do not inherit user settings, skills, extensions or MCP servers.
    save_json(agent / "settings.json", {"shellPath": str(shell),
                                       "compaction": {"enabled": False}, "retry": {"enabled": False}})
    if use_search:
        save_json(agent / "mcp.json", mcp_config())


def event_summary(path):
    usage = Counter()
    tool_calls = Counter()
    tool_errors = Counter()
    assistant_messages = 0
    prices = []
    model = None
    stop = None
    settled = False
    initial_tools = None
    seen_calls = set()
    with path.open(encoding="utf-8", errors="replace") as log:
        for line in log:
            try:
                item = json.loads(line)
            except json.JSONDecodeError:
                continue  # a timeout can leave a partial final line
            event = item.get("type")
            if event == "tool_execution_start" and item["toolCallId"] not in seen_calls:
                seen_calls.add(item["toolCallId"])
                tool_calls[item["toolName"]] += 1
            elif event == "tool_execution_end" and item.get("isError"):
                tool_errors[item["toolName"]] += 1
            elif event == "agent_end" and initial_tools is None:
                initial = next((m for m in item.get("messages", []) if m.get("role") == "system"), {})
                initial_tools = sorted(t["name"] for t in initial.get("toolsAdded", []))
            elif event == "agent_settled":
                settled = not item.get("aborted", False)
            elif event == "message_end" and item["message"].get("role") == "assistant":
                message = item["message"]
                assistant_messages += 1
                model = {"provider": message.get("provider"), "id": message.get("model")}
                stop = message.get("stopReason")
                reported = message.get("usage", {})
                if reported.get("totalTokens", 0) > 0:
                    for source, dest in (("input", "input"), ("output", "output"), ("cacheRead", "cache_read"),
                                         ("cacheWrite", "cache_write"), ("totalTokens", "total")):
                        usage[dest] += reported.get(source, 0)
                    prices.append(reported.get("cost", {}).get("total", 0))
    cost = round(sum(prices), 8) if prices and all(p > 0 for p in prices) else None
    return {"model": model, "stop_reason": stop, "initial_tools": initial_tools,
            "tool_calls": dict(tool_calls), "tool_errors": dict(tool_errors),
            "tokens": dict(usage) if usage else None, "assistant_messages": assistant_messages,
            "cost_usd": cost, "cost_source": "pi-estimate" if cost is not None else None,
            "usage_complete": settled and stop not in ("error", "aborted")}, settled


def read_submission(path):
    # Do not follow model-created symlinks, read pipes or copy uncontrolled trees.
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as f:
        if not stat.S_ISREG(os.fstat(f.fileno()).st_mode):
            raise ValueError("Submission.lean is not a regular file")
        content = f.read(1024 * 1024 + 1)
    if len(content) > 1024 * 1024:
        raise ValueError("Submission.lean exceeds 1 MiB")
    return content


def write_sources(directory, sources):
    for path, content in sources.items():
        dest = directory / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(content)


def read_extras(work):
    sources = {}
    total = 0
    directory = work / "Submission"
    if directory.is_symlink():
        raise ValueError("Submission/ must not be a symlink")
    for root, _, files in os.walk(directory, followlinks=False):
        for name in files:
            if not name.endswith(".lean"):
                continue
            path = Path(root) / name
            content = read_submission(path)
            total += len(content)
            if total > 16 * 1024 * 1024 or len(sources) >= 256:
                raise ValueError("Submission/ exceeds the size or module limit")
            sources[path.relative_to(work).as_posix()] = content
    return sources


def score(docker, work, problem, challenge_export, content, logs, result, *, task=None, extras=None):
    judge = work / "judge"
    build = work / "build"
    judge.mkdir()
    build.mkdir()
    write_sources(build, {"Submission.lean": content, **(extras or {})})
    module, targets, settings = "Submission", problem, None
    if task is not None:
        write_sources(build, task.trusted)
        module, targets, settings = task.solution_module, task.exports, task.config
        if task.wrapper is not None:
            (build / "Solution.lean").write_bytes(task.wrapper)
    shutil.copyfile(challenge_export, judge / "Challenge.ndjson")
    started = time.monotonic()
    try:
        rc = docker.export(build, module, targets, judge / "Submission.ndjson", logs / "build.log")
        if rc != 0:
            result.update(status="rejected" if rc == 1 else "infrastructure_error", reason="submission_build_or_export")
            return
        rc, payload = docker.compare(judge, problem, logs / "judge.json", logs / "judge.log",
                                     solution_module=module, settings=settings)
        steps = payload["report"]
        if rc == 0 and payload["judgement"] == "accepted" and all(
            steps["kernel_reports"][k]["judgement"] == "success" for k in ("Lean default", "nanoda")
        ):
            result.update(status="accepted", reason=None)
        elif rc == 1 and payload["judgement"] == "failure":
            step = next((k for k in ("compare_statements", "check_axioms") if steps[k]["judgement"] == "failure"),
                        "kernel_check")
            result.update(status="rejected", reason=step)
        else:
            result.update(status="infrastructure_error", reason="unexpected_judge_result")
    except subprocess.TimeoutExpired:
        result.update(status="timeout", reason="judge_timeout")
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError):
        result.update(status="infrastructure_error", reason="judge_failed_to_run")
    finally:
        result["judge_seconds"] = round(time.monotonic() - started, 3)


def attempt(args, docker, temp, logs, problem, source, challenge_export, user_agent, *, task=None, prepared=None):
    work = temp / "solver"
    host = temp / "pi-cwd"
    agent = temp / "pi-agent"
    host.mkdir()
    if prepared is not None:
        shutil.copytree(prepared, work)
    else:
        work.mkdir()
        (work / "Submission.lean").write_bytes(source)
    label = uuid.uuid4().hex
    shell = temp / "sandbox-shell"
    use_search = args.profile == "theoremsearch"
    docker.shell(shell, work, label, interactive=use_search, seconds=args.bash_seconds)
    setup_agent(agent, user_agent, shell, use_search)
    tools = PROFILE_TOOLS[args.profile]
    cmd = ["pi", "--mode", "json", "--no-session", "--agent-dir", str(agent), "--no-approve",
           "--no-skills", "--no-prompt-templates", "--no-context-files", "--tools", ",".join(tools),
           "--model", args.model, "--thinking", args.thinking]
    prompt = system_prompt(args)
    if use_search:
        # Load native Pi MCP and our workspace-routed coding tools. Host versions
        # of the file tools must not serve as fallbacks in an evaluation run.
        cmd += ["--no-builtin-tools", "-e", str(WORKSPACE_EXTENSION), "--append-system-prompt", prompt["text"]]
    else:
        cmd += ["--no-extensions", "--no-mcp", "--system-prompt", prompt["text"]]
    started = time.monotonic()
    timed_out = False
    events = logs / "pi.jsonl"
    follow = shlex.join(["tail", "-n", "+1", "-F", "--", str(events)])
    render = shlex.join([sys.executable, str(HERE / "tail_events.py")])
    print(f"Watch in another terminal:\n{follow} | {render}", flush=True)
    try:
        with events.open("wb") as out, (logs / "pi.stderr.log").open("wb") as err, live_tail(events, args.tail):
            rc = subprocess.run([*cmd, args.prompt], cwd=host, stdin=subprocess.DEVNULL,
                                env={**os.environ, "PROOF_HARNESS_SHELL": str(shell)},
                                stdout=out, stderr=err, timeout=args.seconds or None).returncode
    except subprocess.TimeoutExpired:
        timed_out = True
        rc = None
    finally:
        docker.cleanup(label)
    usage, settled = event_summary(events)
    result = {"problem_id": problem, "solver_seconds": round(time.monotonic() - started, 3),
              "judge_seconds": None, "usage": usage}
    if timed_out:
        return {**result, "status": "timeout", "reason": "solver_timeout"}
    if rc or not settled or usage["stop_reason"] in ("error", "aborted"):
        return {**result, "status": "infrastructure_error", "reason": "pi_session_failed"}
    if usage["initial_tools"] != sorted(tools) or set(usage["tool_calls"]) - set(tools):
        return {**result, "status": "infrastructure_error", "reason": "pi_exposed_unexpected_tools"}
    try:
        content = read_submission(work / "Submission.lean")
        extras = read_extras(work)
    except (OSError, ValueError):
        return {**result, "status": "rejected", "reason": "missing_or_invalid_submission"}
    write_sources(logs, {"Submission.lean": content, **extras})
    result["submission_sha256"] = sha256(content).hexdigest()
    if extras:
        result["submission_module_sha256"] = {p: sha256(b).hexdigest() for p, b in extras.items()}
    score(docker, temp, problem, challenge_export, content, logs, result, task=task, extras=extras)
    return result


def run(args):
    env = toolchain_env()
    local_pi = Path(os.environ.get("PI_CODING_AGENT_DIR", Path.home() / ".pi/agent")).expanduser().resolve()
    sysroot = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, env=env, text=True).strip())
    manifest = json.loads((LAKE / "lake-manifest.json").read_bytes())["packages"]
    mathlib = next(p for p in manifest if p["name"] == "mathlib")
    packages = args.packages_dir.resolve() if args.packages_dir else LAKE / ".lake/packages"
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        raise RuntimeError(f"Mathlib cache not ready at {packages}. Run `python3 runner/run.py prepare` first.")
    package_revisions = {p["name"]: p["rev"] for p in manifest}
    for directory in packages.iterdir():
        if (directory / ".lake/build/lib/lean").is_dir() and (args.packages_dir or directory.name not in package_revisions):
            package_revisions[directory.name] = subprocess.check_output(
                ["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()
    if package_revisions["mathlib"] != mathlib["rev"]:
        raise ValueError(f"Expected Mathlib at {mathlib['rev']} in {packages}.")
    try:
        docker = Docker(args.image, sysroot, packages, package_revisions)
    except subprocess.CalledProcessError as exc:
        raise RuntimeError(f"Docker image {args.image!r} is unavailable. Run `python3 runner/run.py prepare` first.") from exc
    prompt = system_prompt(args)
    run_id = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ") + f"-{args.profile}-{uuid.uuid4().hex[:8]}"
    logs = PRIVATE / run_id
    logs.mkdir(mode=0o700, parents=True)
    with TemporaryDirectory(prefix="proof-harness-") as tmp:
        temp = Path(tmp)
        spec, tasks = load_tasks(args.benchmark, args.problem, args.limit, temp)
        data = {"schema_version": 1, "run_id": run_id, "status": "preflight", "started_at": now(),
                "benchmark": spec, "profile": args.profile, "tools": PROFILE_TOOLS[args.profile],
                "model": args.model, "thinking": args.thinking, "timeout_seconds": args.seconds,
                "bash_timeout_seconds": args.bash_seconds,
                "lean_toolchain": env["ELAN_TOOLCHAIN"], "mathlib_revision": mathlib["rev"],
                "docker_image_id": docker.image,
                "pi_version": subprocess.check_output(["pi", "--version"], text=True, timeout=10).strip(),
                "prompt": {"system": prompt["text"], "system_mode": prompt["mode"], "user": args.prompt}, "attempts": [],
                "input_sha256": {task.id: sha256(task.challenge).hexdigest() for task in tasks}}
        if args.packages_dir or set(package_revisions) != {p["name"] for p in manifest}:
            data["package_revisions"] = package_revisions
        if args.profile == "theoremsearch":
            data["theoremsearch_url"] = mcp_config()["mcpServers"]["theoremsearch"]["url"]
        print(f"Run: {ARTIFACTS / run_id / 'run.json'}", flush=True)
        try:
            publish(data)
            if args.profile == "theoremsearch":
                mcp_agent = temp / "mcp-preflight"
                setup_agent(mcp_agent, local_pi, Path("/bin/false"), True)
                preflight = subprocess.check_output(["pi", "mcp", "list", "--json"], text=True,
                    cwd=temp, env={**os.environ, "PI_CODING_AGENT_DIR": str(mcp_agent)}, timeout=30)
                (logs / "mcp-preflight.json").write_text(preflight)
                if not any(s.get("name") == "theoremsearch" and s.get("state") == "connected"
                           and "theorem_search" in s.get("tools", [])
                           for s in json.loads(preflight)["servers"]):
                    raise RuntimeError("TheoremSearch did not connect in Pi's preflight.")
            prepared = {}
            for task in tasks:
                problem = task.id
                print(f"Preflight {problem}", flush=True)
                (logs / problem).mkdir()
                with TemporaryDirectory(prefix="challenge-", dir=temp) as cache:
                    build = Path(cache)
                    write_sources(build, {"Challenge.lean": task.challenge, **task.trusted})
                    rc = docker.export(build, "Challenge", task.exports, temp / f"{problem}.ndjson",
                                       logs / problem / "challenge.log")
                    if rc != 0:
                        raise RuntimeError(f"Challenge failed to elaborate/export: {logs / problem / 'challenge.log'}")
                if task.trusted or len(task.starter) > 1:
                    workspace = prepared[problem] = temp / f"{problem}.starter"
                    write_sources(workspace, {**task.starter, **task.trusted})
                    log = logs / problem / "starter.log"
                    if docker.compile(workspace, "Submission", log, deps_only=True) != 0:
                        raise RuntimeError(f"Solver workspace dependencies failed to build: {log}")
            if args.check:
                data["status"] = "checked"
                return
            data["status"] = "running"
            publish(data)
            for task in tasks:
                problem = task.id
                print(f"Attempting {problem} ({args.profile})", flush=True)
                with TemporaryDirectory(prefix="attempt-", dir=temp) as attempt_dir:
                    result = attempt(args, docker, Path(attempt_dir), logs / problem, problem,
                                     task.starter["Submission.lean"], temp / f"{problem}.ndjson", local_pi,
                                     task=task, prepared=prepared.get(problem))
                data["attempts"].append(result)
                publish(data)
                print(f"{problem}: {result['status']}", flush=True)
                if result["status"] == "infrastructure_error":
                    raise RuntimeError(f"Stopping after an infrastructure error; see {logs / problem}")
            data["status"] = "complete"
        except KeyboardInterrupt:
            data["status"] = "interrupted"
            raise
        except Exception:
            data["status"] = "error"
            raise
        finally:
            data["finished_at"] = now()
            publish(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    prep = sub.add_parser("prepare", help="build the numerical Docker image and fetch the shared Mathlib cache")
    prep.add_argument("--image-only", action="store_true", help="prepare the Docker image without fetching Mathlib")
    start = sub.add_parser("run", help="run one configured profile")
    for p in (prep, start):
        p.add_argument("--image", default=NUMERICAL_IMAGE, help=f"Docker image (default: {NUMERICAL_IMAGE})")
    start.add_argument("--check", action="store_true", help="elaborate and export the slice without invoking a model")
    start.add_argument("--profile", choices=PROFILE_TOOLS, default="bash-only")
    start.add_argument("--model", help="Pi model ID or pattern (required unless --check)")
    start.add_argument("--thinking", choices=["off", "minimal", "low", "medium", "high", "xhigh", "max"], default="medium")
    start.add_argument("--seconds", type=int, default=240, help="wall time per solver attempt (0 disables the limit)")
    start.add_argument("--bash-seconds", type=int, default=DEFAULT_BASH_SECONDS,
                       help=f"wall time limit per Bash command (default: {DEFAULT_BASH_SECONDS})")
    start.add_argument("--benchmark", help="putnambench, lean-eval, or a path to a benchmark manifest JSON")
    start.add_argument("--packages-dir", type=Path, help="prepared package cache directory (must include the pinned Mathlib)")
    selection = start.add_mutually_exclusive_group()
    selection.add_argument("--problem", help="run one problem by its ID; autodetect built-in suite if not specified")
    selection.add_argument("--limit", type=int, help="use only the first N problems of the benchmark's default set")
    start.add_argument("--tail", action="store_true", help="show live agent text, tool calls and tool output")
    start.add_argument("--prompt-file", type=Path, default=DEFAULT_PROMPT,
                       help="solver instructions (default: runner/proof-prompt.md)")
    args = parser.parse_args()
    if args.action == "prepare":
        prepare(args.image, image_only=args.image_only)
    else:
        if args.seconds < 0:
            parser.error("--seconds must be nonnegative")
        if args.bash_seconds <= 0:
            parser.error("--bash-seconds must be positive")
        if not args.check and not (args.model or "").strip():
            parser.error("--model is required unless --check is set")
        args.prompt = args.prompt_file.read_text(encoding="utf-8").strip()
        if not args.prompt:
            parser.error("--prompt-file must contain solver instructions")
        run(args)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        sys.exit(130)
    except (OSError, RuntimeError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        sys.exit(f"Run failed: {exc}")
