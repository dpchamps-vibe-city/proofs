#!/usr/bin/env bash
# TMPDIR may point to any disposable scratch parent. FULL=1 prints the elaborated declarations.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
src=$(cd "$here/../.." && pwd -P)
cd "$src/../../.."
pin=a708f764e6fa63a1c1933139d8ef639e2b814a54beb20195075509214af17bff
tmp=$(mktemp -d "${TMPDIR:-/tmp}/delta-review.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR=$tmp
copy=$tmp/$(basename "$src")
mkdir -p "$copy/Support" "$copy/Submission"
cp -L "$src"/{Challenge.lean,config.json,Submission.lean} "$copy/"
cp -L "$src"/Support/*.lean "$copy/Support/"
cp -L "$src"/Submission/*.lean "$copy/Submission/"

# The supplied pin authenticates the trusted inputs, not the proof under review.
(cd "$copy" && sha256sum --check -) <<'HASHES'
7a62c076f41b7a93141cc43be10f5371a0afbadb66ba95a664690f92a3f75831  Submission.lean
e66b48cbc9dc6ebb7534a5432278487d93791c5b8123a29b47cdae5481b5009a  Submission/Delta.lean
HASHES
bash targets/judge.sh --expect "$pin" "$copy"
jq -e '.judgement == "accepted" and
  ([.report.compare_statements, .report.check_axioms, .report.kernel_reports["Lean default"],
    .report.kernel_reports.nanoda] | all(.judgement == "success"))' "$copy/.judge/report.json"

# Only now add the independent checks and the separate declaration inspection.
cp "$here"/{Checks,Audit}.lean "$copy/"
bash targets/lean.sh "$copy" Checks.lean | tee "$tmp/checks.log"
bash targets/lean.sh "$copy" Audit.lean | tee "$tmp/audit.log" |
  awk -v full="${FULL:-0}" 'full == 1 || /axioms|error:|warning:/'
if grep -E 'sorryAx|Lean\.ofReduce(Bool|Nat)' "$tmp"/{checks,audit}.log; then exit 1; fi
