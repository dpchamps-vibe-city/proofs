#!/usr/bin/env bash
# Stage only source files. Never replace the target's .judge logs or .oleans.
set -euo pipefail
if (( $# > 1 )) || [[ $# == 1 && $1 != --judge ]]; then
  echo "Usage: bash $0 [--judge]" >&2
  exit 2
fi
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
ws=$(cd "$here/../.." && pwd)
tools=$ws/../..
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
out=$scratch/sb_storage_equivalences
mkdir -p "$out/Support" "$out/Submission"
cp -L "$ws"/Support/*.lean "$out/Support/"
cp "$ws"/Submission/*.lean "$out/Submission/"
cp "$ws"/{Submission.lean,Challenge.lean,config.json} "$out/"

# The pinned verdict covers the original submission only, not the following probes.
if [[ ${1:-} == --judge ]]; then
  bash "$tools/judge.sh" --check "$out"
  bash "$tools/judge.sh" --expect ba092d8e2dcaba95e1930414f18cfec8692a895fa93eb9a674ec0b079254a5b4 "$out"
fi
cp "$here/Audit.lean" "$out/"
bash "$tools/lean.sh" "$out" Audit.lean
# Only noPadWitness needs the proper reader's equality test and Nour's obstruction.
cp "$ws/../shared/Proofs/Tronci/Submission/"{MeterSim,Reader,Equality,Nour}.lean "$out/Submission/"
cp "$here/Checks.lean" "$out/"
bash "$tools/lean.sh" "$out" Checks.lean
