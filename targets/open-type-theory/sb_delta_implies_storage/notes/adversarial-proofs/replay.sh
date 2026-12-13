#!/usr/bin/env bash
# Usage: bash .../replay.sh /absolute/path/to/an/existing/scratch-directory
set -euo pipefail
scratch=$(cd "${1:?supply a scratch directory}" && pwd -P)
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
source_dir=$(cd "$here/../.." && pwd -P)
cd "$source_dir/../../.."
tmp=$(mktemp -d "$scratch/delta-storage.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$tmp"
copy="$tmp/sb_delta_implies_storage"
mkdir "$copy"
(cd "$source_dir" && cp -L --parents config.json Challenge.lean Support/*.lean \
    Submission.lean Submission/*.lean "$copy/")

# The supplied trusted-input pin does not include the solution. Identify it too.
(cd "$copy" && sha256sum -c - <<'SHA'
45c98028c0c207b26c4d9d36087bee1bf60f7346160f4caca6c46aef12e05b86  Submission.lean
0691aed54c5e9fee22462ba8e0fc5756c73e058a100fe1120829293546d966a8  Submission/FirstHit.lean
2a9d6290cd3a01e835909f9e72e6def1a9bf2ac4c4245017c61103f999cd08f1  Submission/StorageBridge.lean
SHA
)
pin=744159e301f722e8faefb4fc981496d806e100aeaf3afdcd90b1f8f9c6408525
bash targets/judge.sh --expect "$pin" "$copy"
jq -e '.judgement == "accepted" and
  ([.report.compare_statements, .report.check_axioms, .report.kernel_reports["Lean default"],
    .report.kernel_reports.nanoda] | all(.judgement == "success"))' "$copy/.judge/report.json"

# The review files are not present during the judge run. Checks builds Fixture first.
cp "$here"/{Fixture,Checks,Runs,Audit}.lean "$copy/"
bash targets/lean.sh "$copy" Checks.lean
bash targets/lean.sh "$copy" Runs.lean
bash targets/lean.sh "$copy" Audit.lean
