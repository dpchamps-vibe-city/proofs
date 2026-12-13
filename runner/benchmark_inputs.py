"""Benchmark-to-workspace adapters. The solver and judge do not select problem IDs."""

from dataclasses import dataclass
import json
from pathlib import Path
import re
import runpy
import subprocess
import tomllib

from sandbox import AXIOMS

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
NAME = re.compile(r"[A-Za-z0-9_-]{1,160}")
PUTNAM = json.loads((HERE / "putnam-dev.json").read_text())
LEAN_EVAL_REV = "063acb7e9c63ae1c1a6b40fcecd58c5406796994"
BUILTINS = {"putnambench": ROOT / "benchmarks/putnambench", "lean-eval": ROOT / "benchmarks/lean-eval"}


@dataclass
class Task:
    id: str
    challenge: bytes
    starter: dict[str, bytes]
    trusted: dict[str, bytes]
    wrapper: bytes | None
    config: dict

    @property
    def solution_module(self):
        return "Solution" if self.wrapper is not None else "Submission"

    @property
    def exports(self):
        return [*self.config["theorem_names"], *self.config.get("definition_names", []),
                *self.config["permitted_axioms"]]


def checkout(path, revision):
    if not (path / ".git").exists():
        raise RuntimeError(f"Missing {path}. Run bash benchmarks/fetch.sh first.")
    git = ["git", "-C", str(path)]
    head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    dirty = subprocess.check_output([*git, "status", "--porcelain"], text=True)
    if head != revision or dirty:
        raise RuntimeError(f"Expected a clean checkout at {revision}: {path}")


def sources(root, directory):
    return {p.relative_to(root).as_posix(): p.read_bytes()
            for p in sorted((root / directory).rglob("*.lean")) if p.is_file()}


def workspace_task(root, problem):
    path = root / problem
    config = json.loads((path / "config.json").read_bytes())
    wrapper = (path / "Solution.lean").read_bytes() if (path / "Solution.lean").is_file() else None
    if config.get("challenge_module", "Challenge") != "Challenge" or config.get(
        "solution_module", "Solution" if wrapper is not None else "Submission"
    ) != ("Solution" if wrapper is not None else "Submission"):
        raise ValueError(f"{problem}: workspace modules must use Challenge and Solution (or Submission).")
    judge = {"theorem_names": config.get("theorem_names", []), "definition_names": config.get("definition_names", []),
             "permitted_axioms": config.get("permitted_axioms", AXIOMS)}
    if (not judge["theorem_names"] and not judge["definition_names"]) or any(
        not isinstance(names, list) or not all(isinstance(n, str) and n and not n.startswith('-') for n in names)
        for names in judge.values()
    ):
        raise ValueError(f"{problem}: expected lists of Lean target/axiom names and at least one target.")
    challenge = (path / "Challenge.lean").read_bytes()
    deps = path / "ChallengeDeps.lean"
    trusted = sources(path, "Support")
    if deps.is_file():
        trusted[deps.name] = deps.read_bytes()
    starter = {"Submission.lean": (path / "Submission.lean").read_bytes(), **sources(path, "Submission")}
    return Task(problem, challenge, starter, trusted, wrapper, judge)


def load_tasks(benchmark, problem, limit, staging):
    if problem is not None and not NAME.fullmatch(problem):
        raise ValueError(f"Invalid problem ID: {problem!r}")
    if benchmark is None and problem is not None:
        matches = []
        if (BUILTINS["putnambench"] / "lean4/src" / f"{problem}.lean").is_file():
            matches.append("putnambench")
        if (BUILTINS["lean-eval"] / "generated" / problem / "config.json").is_file():
            matches.append("lean-eval")
        if len(matches) != 1:
            reason = "Ambiguous" if matches else "Unknown"
            raise ValueError(f"{reason} problem {problem!r}. Use --benchmark to specify its suite.")
        benchmark = matches[0]
    legacy_default = benchmark is None
    benchmark = benchmark or "putnambench"

    if benchmark == "putnambench":
        root = BUILTINS[benchmark]
        checkout(root, PUTNAM["revision"])
        directory = root / "lean4/src"
        ids = [problem] if problem is not None else PUTNAM["problems"] if legacy_default else sorted(
            path.stem for path in directory.glob("putnam_*.lean"))
        spec = {"benchmark": benchmark, "revision": PUTNAM["revision"], "track": "with-answer"}
        rewrite = runpy.run_path(str(root / "lean4/scripts/rewrite_solutions.py"))["rewrite_solutions"]

        def task(name):
            original = directory / f"{name}.lean"
            if not original.is_file():
                raise ValueError(f"Unknown PutnamBench problem {name!r}.")
            dest = staging / f"{name}.lean"
            rewrite(original, dest)
            src = dest.read_bytes()
            return Task(name, src, {"Submission.lean": src}, {}, None,
                        {"theorem_names": [name], "permitted_axioms": AXIOMS})
    else:
        if benchmark == "lean-eval":
            root = BUILTINS[benchmark]
            checkout(root, LEAN_EVAL_REV)
            directory = root / "generated"
            members = {m["problem_id"]: m["statement_revision"] for m in tomllib.loads(
                (root / "manifests/sets/v1.toml").read_text())["members"]}
            ids = [problem] if problem is not None else list(members)
            spec = {"benchmark": benchmark, "revision": LEAN_EVAL_REV,
                    "track": "v1" if all(name in members for name in ids) else "catalog"}
        else:
            manifest = Path(benchmark).resolve()
            data = json.loads(manifest.read_bytes())
            directory = (manifest.parent / data["workspace_dir"]).resolve()
            ids = [problem] if problem is not None else data.get("problems") or sorted(
                p.name for p in directory.iterdir() if (p / "config.json").is_file())
            spec = {"benchmark": data["benchmark"], "revision": data["revision"], "track": data.get("track", "")}

        def task(name):
            if not (directory / name / "config.json").is_file():
                raise ValueError(f"Unknown problem {name!r} in {spec['benchmark']} ({directory}).")
            return workspace_task(directory, name)

    if not ids or not all(isinstance(x, str) and NAME.fullmatch(x) for x in ids) or len(ids) != len(set(ids)):
        raise ValueError("Expected distinct problem IDs using letters, digits, underscores, or hyphens.")
    if limit is not None and not 1 <= limit <= len(ids):
        raise ValueError(f"--limit must be between 1 and {len(ids)}.")
    spec["problems"] = ids[:limit]
    tasks = [task(name) for name in spec["problems"]]
    if benchmark == "lean-eval":
        spec["statement_revisions"] = {t.id: tomllib.loads(
            (root / "manifests/problems" / f"{t.id}.toml").read_text())["statement_revision"] for t in tasks}
    spec["targets"] = {t.id: t.config for t in tasks}
    return spec, tasks
