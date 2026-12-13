"""Run Lean and Bash in disposable, networkless Docker containers."""

import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import uuid

AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
DEFAULT_BASH_SECONDS = 45
CONTAINER_PATH = "/usr/local/bin:/usr/bin:/bin:/lean/bin"
# The additional roots exported by Lake comparator in the pinned Lean release.
EXPORT_ROOTS = [
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind", *AXIOMS,
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk",
    "Char", "optParam", "autoParam", "semiOutParam", "outParam",
]


# Lean itself parses import headers. Only workspace modules are built here;
# prebuilt package imports are resolved through the shared Lean search paths.
BUILD_MODULE = r'''
declare -A compiled visiting
build() {
    local file="$1" mode="${2:-full}" deps dep
    [[ ${compiled["$file"]:-} != yes ]] || return 0
    if [[ ${visiting["$file"]:-} == yes ]]; then
        printf 'Cyclic workspace import: %s\n' "$file" >&2
        return 1
    fi
    visiting["$file"]=yes
    deps=$(lean --src-deps "$file")
    while IFS= read -r dep; do
        if [[ "$dep" == /work/*.lean ]]; then
            build "$dep"
        fi
    done <<< "$deps"
    if [[ "$mode" == full ]]; then
        lean -DautoImplicit=false -o "${file%.lean}.olean" "$file"
    fi
    unset 'visiting[$file]'
    compiled["$file"]=yes
}
build "/work/$1.lean" "$2"
'''


def theorem_names(theorems):
    return [theorems] if isinstance(theorems, str) else list(theorems)


class Docker:
    def __init__(self, image, sysroot, packages, package_names):
        self.binary = shutil.which("docker")
        if not self.binary:
            raise RuntimeError("Docker is required to isolate Bash and the judge.")
        self.image = subprocess.check_output(
            [self.binary, "image", "inspect", "--format={{.Id}}", image], text=True, timeout=15
        ).strip()
        self.sysroot = sysroot
        self.packages = packages
        self.lean_path = ":".join(["/work", *(f"/deps/{name}/.lake/build/lib/lean" for name in package_names)])
        self.src_path = ":".join(["/work", *(f"/deps/{name}" for name in package_names)])

    def command(self, work, *, writable=False, deps=True):
        def mount(src, dst, ro):
            path = str(src.resolve())
            if any(c in path for c in ',"\n\r'):
                raise RuntimeError(f"Unsupported Docker mount path: {path!r}")
            return ["--mount", f"type=bind,source={path},target={dst}" + (",readonly" if ro else "")]

        args = [self.binary, "run", "--rm", "--init", "--pull=never", "--network=none",
                "--read-only", "--cap-drop=ALL", "--security-opt=no-new-privileges",
                "--user", f"{os.getuid()}:{os.getgid()}", "--pids-limit=128", "--cpus=2",
                "--memory=4g", "--memory-swap=4g", "--log-driver=none",
                "--ulimit", "fsize=67108864:67108864", "--tmpfs", "/tmp:rw,nosuid,nodev,size=256m",
                "--env", "HOME=/tmp", "--env", f"PATH={CONTAINER_PATH}",
                "--env", "LEAN_NUM_THREADS=2", "--env", "OPENBLAS_NUM_THREADS=2", "--env", "OMP_NUM_THREADS=2",
                "--workdir", "/work"]
        args += mount(self.sysroot, "/lean", True) + mount(work, "/work", not writable)
        if deps:
            args += mount(self.packages, "/deps", True) + ["--env", f"LEAN_PATH={self.lean_path}",
                "--env", f"LEAN_SRC_PATH={self.src_path}"]
        return args

    def shell(self, path, work, label, *, interactive=False, seconds=DEFAULT_BASH_SECONDS):
        cmd = self.command(work, writable=True)
        if interactive:
            cmd.append("--interactive")  # Native write/edit pass file contents over stdin.
        cmd += [
            "--label", f"proof-harness.attempt={label}", "--entrypoint", "/usr/bin/timeout",
            self.image, "--kill-after=2", str(seconds), "/bin/bash", "--noprofile", "--norc", "-c",
        ]
        path.write_text('#!/bin/sh\n[ "$#" -eq 2 ] && [ "$1" = -c ] || exit 64\n'
                        f'exec {shlex.join(cmd)} "$2"\n')
        path.chmod(0o700)

    def cleanup(self, label):
        try:
            ids = subprocess.check_output(
                [self.binary, "ps", "-aq", "--filter", f"label=proof-harness.attempt={label}"],
                text=True, timeout=8,
            ).split()
            if ids:
                subprocess.run([self.binary, "rm", "-f", *ids], stdout=subprocess.DEVNULL, timeout=8)
        except (OSError, subprocess.SubprocessError):
            pass  # Each Bash container also has its own hard time limit.

    def run(self, work, args, *, writable=False, deps=True, stdout, stderr, timeout=90):
        name = f"proof-harness-{uuid.uuid4().hex}"
        cmd = self.command(work, writable=writable, deps=deps) + ["--name", name, self.image, *args]
        try:
            return subprocess.run(cmd, stdout=stdout, stderr=stderr, timeout=timeout).returncode
        except (subprocess.TimeoutExpired, KeyboardInterrupt):
            subprocess.run([self.binary, "rm", "-f", name], stdout=subprocess.DEVNULL,
                           stderr=subprocess.DEVNULL, timeout=8)
            raise

    def compile(self, work, module, log, *, deps_only=False):
        args = ["/bin/bash", "-ec", BUILD_MODULE, "build-module", module, "deps-only" if deps_only else "full"]
        with log.open("wb") as out:
            return self.run(work, args, writable=True, stdout=out, stderr=subprocess.STDOUT)

    def export(self, work, module, theorems, dest, log):
        targets = list(dict.fromkeys([*theorem_names(theorems), *EXPORT_ROOTS]))
        export = shlex.join(["leanexport", module, "--", *targets])
        with dest.open("wb") as out, log.open("wb") as err:
            rc = self.run(work, ["/bin/bash", "-ec", f"{{ {BUILD_MODULE}\n}} >&2\nexec {export}",
                                 "build-and-export", module, "full"], writable=True, stdout=out, stderr=err)
        return rc

    def compare(self, work, theorems, report_path, log, *, solution_module="Submission", settings=None):
        config = {"challenge_module": "Challenge", "solution_module": solution_module,
                  "theorem_names": theorem_names(theorems), "permitted_axioms": AXIOMS, **(settings or {}),
                  "external_kernels": {"nanoda": ["/lean/bin/nanoda_bin"]}}
        (work / "config.json").write_text(json.dumps(config))
        # Only prebuilt exports enter this read-only container. It never elaborates
        # solution source. Docker supplies the isolation normally provided by bwrap.
        with report_path.open("wb") as out, log.open("wb") as err:
            rc = self.run(work, ["lake", "comparator", "--json", "--config", "/work/config.json",
                                 "--challenge-from-export", "/work/Challenge.ndjson",
                                 "--solution-from-export", "/work/Submission.ndjson",
                                 "--inadvisably-no-sandbox"], deps=False, stdout=out, stderr=err)
        return rc, json.loads(report_path.read_bytes())
