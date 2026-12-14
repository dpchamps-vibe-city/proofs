#!/usr/bin/env bash
# Run from the repository root. Argument: an existing scratch directory outside the checkout.
set -euo pipefail
export LC_ALL=C
ws=targets/open-type-theory/sb_delta_without_separation
pin=660e326049f92f21ac56c41417ef55f2e1682b82ede446eeec98eb79c30cc674
scratch=$(realpath -e -- "${1:?give a scratch directory}")
work=$(mktemp -d "$scratch/delta-review.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export TMPDIR=$work
copy=$work/${ws##*/}
mkdir -p "$copy/Support" "$copy/Submission"
cp "$ws"/{Challenge.lean,config.json,Submission.lean} "$copy/"
cp -L "$ws"/Support/*.lean "$copy/Support/"
cp "$ws"/Submission/*.lean "$copy/Submission/"

# The judge pin covers trusted inputs only. Identify the submitted sources too.
hash=$(cd "$copy" && sha256sum Submission.lean Submission/*.lean | sha256sum)
if [[ ${hash%% *} != 33e550f5ec0ca1449a2fd8e62a21996e49992723dff80b7dd763bd5df0d95fcd ]]; then
  echo "Different submission from the reviewed one: $hash" >&2
  exit 1
fi
bash targets/judge.sh --expect "$pin" "$copy"
jq '.report | {statement: .compare_statements.judgement, axioms: .check_axioms.judgement,
               kernels: (.kernel_reports | map_values(.judgement))}' "$copy/.judge/report.json"

# The review files are separate Lean entry points, never part of the judge run.
cp "$ws"/notes/adversarial-proofs/{Checks,Audit}.lean "$copy/"
bash targets/lean.sh "$copy" Checks.lean
bash targets/lean.sh "$copy" Audit.lean
