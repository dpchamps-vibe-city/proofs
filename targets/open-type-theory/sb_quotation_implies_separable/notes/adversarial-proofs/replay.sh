#!/usr/bin/env bash
# Run with bash and an existing disposable scratch directory as the sole argument.
set -euo pipefail
[[ $# == 1 && -d $1 ]] || { echo "usage: bash $0 SCRATCH_DIR" >&2; exit 2; }
scratch=$(cd "$1" && pwd -P)
here=$(cd "$(dirname "$0")" && pwd -P)
source_dir=$(cd "$here/../.." && pwd -P)
cd "$source_dir/../../.."
case "$scratch/" in "$PWD/"*) echo 'Use scratch outside the repository' >&2; exit 2;; esac
tmp=$(mktemp -d "$scratch/quotation-review.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR=$tmp
copy=$tmp/${source_dir##*/}
mkdir -p "$copy/Support"
cp -L "$source_dir"/{config.json,Challenge.lean,Submission.lean} "$copy/"
cp -L "$source_dir"/Support/*.lean "$copy/Support/"
# This submission has no helper directory or additional trusted roots.
for path in Submission ChallengeDeps.lean Solution.lean; do
  [[ ! -e $source_dir/$path ]] || { echo "Unexpected additional source: $path" >&2; exit 2; }
done
pin=755a070d45eb2b03ae9408ee076a753ee9f33de6783262570ba33bda116c50af
solution=4ae77f4e7cfc7d86bd6b776897b220fe422a420531f084e07602934b33e1ea21
printf '%s  %s\n' "$solution" "$copy/Submission.lean" | sha256sum -c -
bash targets/judge.sh --expect "$pin" "$copy"
jq -e '.judgement == "accepted" and (.report | [.compare_statements, .check_axioms,
  .kernel_reports["Lean default"], .kernel_reports.nanoda] | all(.judgement == "success"))' \
  "$copy/.judge/report.json"

# Only now add the review material. Inspected is separate from the actual
# Submission module; the suffix needs the private numeric code and handlers.
cp "$here"/{Checks.lean,Diagonal.lean} "$copy/"
cp "$copy/Submission.lean" "$copy/Inspected.lean"
tee -a "$copy/Inspected.lean" < "$here/Audit.lean" >/dev/null
bash targets/lean.sh "$copy" Checks.lean
bash targets/lean.sh "$copy" Inspected.lean
bash targets/lean.sh "$copy" Diagonal.lean
