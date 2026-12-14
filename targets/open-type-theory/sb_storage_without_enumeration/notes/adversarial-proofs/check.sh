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
bash targets/judge.sh --expect bee67fd82751f245f4202ca2f31f970dc67b60caa94ec0d5f95e5d7da46254b7 "$out"
cp "$here/Checks.lean" "$out/"
bash targets/lean.sh "$out" Checks.lean
