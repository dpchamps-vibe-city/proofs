#!/usr/bin/env bash
# Fresh source-only copy with the same basename; do not write into the workspace.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
ws=$(cd "$here/../.." && pwd)
repo=$(cd "$ws/../../.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
out=$scratch/${ws##*/}
mkdir -p "$out/Support" "$out/Submission"
cp -L "$ws"/Support/*.lean "$out/Support/"
cp "$ws"/Submission/*.lean "$out/Submission/"
cp "$ws"/{Submission.lean,Challenge.lean,config.json} "$out/"
cd "$repo"
bash targets/judge.sh --expect 302d901271d11d3e7d0cf4d97d667b4e762ec49e390bf6d47ef0c747332c9049 "$out"
# Extra support is for the nonvacuity probe only; it was not in the judged copy.
cp "$ws/../shared/Support/"{StatmanBarendregt,TronciKrivine,TronciQuote}.lean "$out/Support/"
cp "$here/Checks.lean" "$out/"
bash targets/lean.sh "$out" Checks.lean
