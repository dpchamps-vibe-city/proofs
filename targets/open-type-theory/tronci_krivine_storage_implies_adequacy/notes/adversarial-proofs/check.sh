#!/usr/bin/env bash
# Replay the review without writing build products or judge logs to the target.
set -euo pipefail
if (( $# > 1 )) || [[ $# == 1 && $1 != --judge ]]; then
  echo "Usage: bash $0 [--judge]" >&2
  exit 2
fi

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
ws=$(cd "$here/../.." && pwd)
shared=$ws/../shared
tools=$ws/../..
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
out=$scratch/robust
mkdir -p "$out/Support" "$out/Submission"
cp -L "$ws"/Support/*.lean "$shared/Support/TronciQuote.lean" "$out/Support/"
cp "$ws"/Submission/*.lean "$shared/Proofs/Tronci/Submission/Recode.lean" "$out/Submission/"

if [[ ${1:-} == --judge ]]; then
  # This challenge has its own root module, not the target's Submission.lean.
  cp "$here"/{Closed,Strengthen}.lean "$out/Submission/"
  for file in Challenge.lean Submission.lean config.json; do
    cp "$here/robust/$file.in" "$out/$file"
  done
  bash "$tools/judge.sh" "$out"
else
  cp "$ws/Submission.lean" "$here"/*.lean "$out/"
  for file in Audit.lean Zero.lean Closed.lean Strengthen.lean; do
    bash "$tools/lean.sh" "$out" "$file"
  done
fi
