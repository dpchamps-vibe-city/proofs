#!/usr/bin/env python3
"""Check fixed benchmark fixtures; this is not a runner for model submissions."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN_EVAL = ROOT / "benchmarks/lean-eval"
PUTNAM = ROOT / "benchmarks/putnambench/lean4/src/putnam_1988_b1.lean"
NAMES = ["two_plus_two_eq_four", "putnam_1988_b1"]
RING_PROOF = """  intro a ha b hb
  refine ⟨a - 1, b - 1, 1, by omega, by omega, by decide, ?_⟩
  ring"""


def statement(path, digest, header, hole):
    source = path.read_bytes()
    if sha256(source).hexdigest() != digest:
        raise RuntimeError(f"Benchmark fixture differs from the pinned source: {path}")
    text = source.decode("utf-8")
    if not text.startswith(header) or not text.endswith(hole):
        raise RuntimeError(f"Unexpected benchmark fixture layout: {path}")
    return text.removeprefix(header).removesuffix(hole).strip()


def mathlib_revision(path):
    requires = tomllib.loads(path.read_text())["require"]
    return next(p["rev"] for p in requires if p["name"] == "mathlib")


def stage_fixtures(directory):
    two = statement(
        LEAN_EVAL / "generated/two_plus_two/Challenge.lean",
        "cfe3cc12caa3ef57ccb6114ca41241c0e6636c4a14d5b30db06745771a67f6f6",
        "import Mathlib\n\n", " := by\n  sorry\n",
    )
    putnam = statement(
        PUTNAM, "4b0ab54f3816878d9f1b92b5c4647c37b9b06a311678b1860ad7e60cddc59bb4",
        "import Mathlib\n\nopen Set Filter Topology\n\n", " :=\nsorry\n",
    )
    for module, first, first_proof, second_proof in (
        ("Challenge", two, "  sorry", "  sorry"),
        ("Solution", two, "  decide", RING_PROOF),
        ("WithSorry", two, "  sorry", RING_PROOF),
        ("WrongStatement", "theorem two_plus_two_eq_four : True", "  trivial", RING_PROOF),
    ):
        text = f"import Mathlib.Tactic.Ring\n\n{first} := by\n{first_proof}\n\n{putnam} := by\n{second_proof}\n"
        (directory / f"{module}.lean").write_text(text, encoding="utf-8")


def prepare_mathlib(env):
    # Mathlib's cache tool requires a local lean-toolchain file even if Elan has
    # already selected the root pin. Supply a temporary copy, not a second pin.
    toolchain = HERE / "lean-toolchain"
    with toolchain.open("x") as pin:
        try:
            pin.write(env["ELAN_TOOLCHAIN"] + "\n")
            pin.flush()
            subprocess.run(["lake", "exe", "cache", "get", "Mathlib.Tactic.Ring"], cwd=HERE, env=env, check=True)
        finally:
            toolchain.unlink()


def check_bwrap(env):
    bwrap = env.get("COMPARATOR_BWRAP", "bwrap")
    result = subprocess.run([bwrap, "--version"], capture_output=True, text=True, check=True)
    version = re.fullmatch(r"bubblewrap (\d+)\.(\d+)\.(\d+)\s*", result.stdout)
    if not version or tuple(map(int, version.groups())) < (0, 12, 0):
        raise RuntimeError(f"Need bubblewrap 0.12.0+ for sandboxed checking; found {result.stdout.strip()!r}.")
    subprocess.run([bwrap, "--unshare-user", "--ro-bind", "/", "/", "--", "/usr/bin/true"], check=True)


def judge(env, directory, nanoda, trusted_only):
    config_path = directory / "comparator.json"
    config = {
        "challenge_module": "Challenge",
        "theorem_names": NAMES,
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "external_kernels": {"nanoda": [str(nanoda)]},
    }
    for module, rejected_at, label in (
        ("Solution", None, "LeanEval two_plus_two and PutnamBench 1988 B1 accepted by Lean and NanoDa"),
        ("WithSorry", "check_axioms", "sorry rejected at the axiom check"),
        ("WrongStatement", "compare_statements", "changed theorem statement rejected"),
    ):
        config["solution_module"] = module
        config_path.write_text(json.dumps(config), encoding="utf-8")
        cmd = ["lake", "comparator", "--json", "--config", str(config_path)]
        if trusted_only:
            cmd.append("--inadvisably-no-sandbox")
        result = subprocess.run(cmd, cwd=HERE, env=env, capture_output=True, text=True, timeout=180)
        try:
            verdict = json.loads(result.stdout)
            report = verdict["report"]
            passed = verdict["sandboxed"] is (not trusted_only)
            if rejected_at:
                step = report[rejected_at]
                passed &= (result.returncode == 1 and verdict["judgement"] == "failure"
                           and step["judgement"] == "failure")
                if module == "WithSorry":
                    passed &= "sorryAx" in json.dumps(step["output"])
            else:
                passed &= result.returncode == 0 and verdict["judgement"] == "accepted"
                passed &= all(report["kernel_reports"][kernel]["judgement"] == "success"
                              for kernel in ("Lean default", "nanoda"))
        except (ValueError, KeyError, TypeError):
            passed = False
        if not passed:
            raise RuntimeError(f"{module}: unexpected comparator result (exit {result.returncode})\n"
                               f"{result.stdout}{result.stderr}")
        print(f"PASS: {label}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", action="store_true", help="fetch the pinned Mathlib cache for the fixtures")
    parser.add_argument("--trusted-fixtures-only", action="store_true",
                        help="run these fixed fixtures without bubblewrap; never for model output")
    args = parser.parse_args()
    env = {**os.environ, "ELAN_TOOLCHAIN": (ROOT / "lean-toolchain").read_text().strip(),
           "GIT_TERMINAL_PROMPT": "0", "MATHLIB_NO_CACHE_ON_UPDATE": "1"}
    if args.trusted_fixtures_only:
        print("Running fixed, trusted fixtures only; sandboxing is NOT tested.", flush=True)
    else:
        check_bwrap(env)
    if mathlib_revision(HERE / "lakefile.toml") != mathlib_revision(LEAN_EVAL / "lakefile.toml"):
        raise RuntimeError("Smoke test and LeanEval Mathlib pins differ.")
    directory = HERE / ".fixtures"
    directory.mkdir()  # Refuse concurrent runs or leftovers rather than overwrite.
    try:
        stage_fixtures(directory)
        if args.prepare:
            prepare_mathlib(env)
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=HERE, env=env, text=True).strip()
        judge(env, directory, Path(prefix) / "bin/nanoda_bin", args.trusted_fixtures_only)
    finally:
        shutil.rmtree(directory)


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, subprocess.SubprocessError) as exc:
        sys.exit(f"Smoke tests failed: {exc}")
