#!/usr/bin/env bash
# From repository root: bash targets/open-type-theory/sb_classification/notes/adversarial-proofs/replay.sh [--all]
# Default: independent probes. --all: first judge the unmodified submission,
# then check the probes and print the submitted declarations/axioms separately.
set -euo pipefail
export LC_ALL=C
case "$*" in ''|--all) ;; *) echo 'usage: replay.sh [--all]' >&2; exit 2 ;; esac
ws=targets/open-type-theory/sb_classification
proofs=$ws/notes/adversarial-proofs
pin=8a81ad4d29dbdfaef8724712443ac0abc8e3df74fefce60537bfd512f4787ed9
solution=106cda1e6ce4dda96d0dafce78bebc616f3024493617f5b0e571dfc4627e685a
scratch=$(mktemp -d "${TMPDIR:-/tmp}/sbc-replay.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export TMPDIR=$scratch
copy=$scratch/sb_classification
mkdir -p "$copy"/{Support,Submission}
cp -L "$ws"/{Challenge.lean,config.json,Submission.lean} "$copy/"
for dir in Support Submission; do cp -L "$ws/$dir/"*.lean "$copy/$dir/"; done
[[ $(bash targets/judge.sh --pin "$copy" 2>/dev/null) == "$pin" ]] || {
  echo 'Trusted inputs differ from the reviewed pin.' >&2; exit 2;
}
actual=$(cd "$copy" && sha256sum Submission.lean Submission/*.lean | sha256sum | cut -d' ' -f1)
[[ $actual == "$solution" ]] || { echo "Submission differs from the reviewed sources: $actual" >&2; exit 2; }
if [[ ${1:-} == --all ]]; then
  bash targets/judge.sh --expect "$pin" "$copy"
  jq -e '.judgement == "accepted" and .report.compare_statements.judgement == "success"
    and .report.check_axioms.judgement == "success"
    and .report.kernel_reports["Lean default"].judgement == "success"
    and .report.kernel_reports.nanoda.judgement == "success"' "$copy/.judge/report.json"
fi
cp "$proofs/Checks.lean" "$copy/"
bash targets/lean.sh "$copy" Checks.lean
if [[ ${1:-} == --all ]]; then
  cp "$proofs/Audit.lean" "$copy/"
  bash targets/lean.sh "$copy" Audit.lean
fi
