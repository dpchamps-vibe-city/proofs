#!/usr/bin/env bash
# From this checkout: bash path/to/replay.sh /absolute/path/to/session-scratchpad
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
src=$(cd "$here/../.." && pwd -P)
cd "$src/../../.."
scratch=$(realpath -e "${1:?supply an existing scratch directory}")
work=$(mktemp -d "$scratch/delta-review.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export TMPDIR="$work"
copy=$work/sb_delta_implies_separable
mkdir -p "$copy"/{Support,Submission}
cp -L "$src"/{Challenge.lean,config.json,Submission.lean} "$copy/"
cp -L "$src"/Support/*.lean "$copy/Support/"
cp -L "$src"/Submission/*.lean "$copy/Submission/"
# The judge pin binds the trusted inputs, not these two solution files.
(cd "$copy" && sha256sum -c -) <<'HASHES'
27864e4a32245b7971d0f912d3909658bf7d6d23ba48301fd73c7beb44b1823a  Submission.lean
0691aed54c5e9fee22462ba8e0fc5756c73e058a100fe1120829293546d966a8  Submission/FirstHit.lean
HASHES
pin=4524b6c52ba179d2e333e97385d24ffd12509c5e6bde59b6a46dcbb9e3bd10c2
bash targets/judge.sh --expect "$pin" "$copy"
jq -e '.report | [.compare_statements, .check_axioms, .kernel_reports["Lean default"],
  .kernel_reports.nanoda] | map(.judgement) | select(all(. == "success"))' "$copy/.judge/report.json"

# Only after judging: inspect elaboration and run the review proofs locally.
cp "$here"/{Audit,Checks}.lean "$copy/"
bash targets/lean.sh "$copy" Audit.lean
bash targets/lean.sh "$copy" Checks.lean

# Repeat with *no submission theorems* available, just the six syntax definitions.
bare=$work/defs-only
mkdir -p "$bare"/{Support,Submission}
cp "$copy"/Support/*.lean "$bare/Support/"
cp "$copy/Checks.lean" "$bare/"
awk '/^import Support\.|^namespace FirstHit$|^open Tronci |^end FirstHit$/ {print}
     /^def / {keep=1} /^$/ {keep=0} keep {print}' \
  "$copy/Submission/FirstHit.lean" > "$bare/Submission/FirstHit.lean"
echo 'Definitions-only replay:'
bash targets/lean.sh "$bare" Checks.lean
