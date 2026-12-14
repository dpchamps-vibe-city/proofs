#!/usr/bin/env bash
# From the repo root: bash path/to/replay.sh [--submission]
set -euo pipefail
export LC_ALL=C
ws=targets/open-type-theory/sb_delta_without_storage
art=$ws/notes/adversarial-proofs
pin=9468072b380940bb6a2a239c0de0942c402cc172db41d9ce27176ea33d055a6d
solver=05e5781ae5bffa85781b6c3e9569d8b5824f41af14b2ce2a02fb0732ecb3485d
[[ $# == 0 || ( $# == 1 && $1 == --submission ) ]] || exit 2
scratch=$(mktemp -d "${TMPDIR:-/tmp}/sb-review.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
export TMPDIR=$scratch
copy=$scratch/${ws##*/}
mkdir -p "$copy/Support"
cp "$ws"/{Challenge.lean,config.json} "$copy/"
cp -L "$ws"/Support/*.lean "$copy/Support/"
actual=$(bash targets/judge.sh --pin "$copy" 2>/dev/null)
[[ $actual == "$pin" ]] || { echo "Unexpected trusted digest: $actual" >&2; exit 2; }

if [[ $# == 1 ]]; then
  mkdir "$copy/Submission"
  cp "$ws/Submission.lean" "$copy/"
  cp "$ws"/Submission/*.lean "$copy/Submission/"
  actual=$(cd "$copy" && sha256sum Submission.lean Submission/*.lean | sha256sum | cut -d' ' -f1)
  [[ $actual == "$solver" ]] || { echo "Not the reviewed submission: $actual" >&2; exit 2; }
  bash targets/judge.sh --expect "$pin" "$copy"
  jq '.report | [.compare_statements, .check_axioms, .kernel_reports[]] | map(.judgement)' \
    "$copy/.judge/report.json"
fi

cp "$art/Checks.lean" "$copy/"
bash targets/lean.sh "$copy" Checks.lean
if [[ $# == 1 ]]; then
  cp "$art/Audit.lean" "$copy/"
  bash targets/lean.sh "$copy" Audit.lean
fi
