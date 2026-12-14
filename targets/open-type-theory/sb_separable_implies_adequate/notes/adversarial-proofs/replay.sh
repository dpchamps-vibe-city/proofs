#!/usr/bin/env bash
# bash replay.sh /absolute/scratch/directory [--submission]
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd -P)
src=$(cd "$here/../.." && pwd -P)
base=$(cd "${1:?supply a scratch directory}" && pwd -P)
[[ $# == 1 || ( $# == 2 && $2 == --submission ) ]] || exit 2
cd "$src/../../.."
tmp=$(mktemp -d "$base/sep-adequate.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$tmp"
copy="$tmp/${src##*/}"
mkdir -p "$copy/Support"
cp -L "$src"/{Challenge.lean,config.json} "$copy/"
cp -L "$src"/Support/*.lean "$copy/Support/"
pin=92c61ae25a64b9d554914fd788169bca2e84991f7c2a4aa189a2794aeb36140e
[[ $(bash targets/judge.sh --pin "$copy" 2>/dev/null) == "$pin" ]] || {
  echo 'Trusted sources differ from the review pin.' >&2; exit 2;
}
if [[ ${2:-} == --submission ]]; then
  mkdir "$copy/Submission"
  cp "$src/Submission.lean" "$copy/"
  cp "$src"/Submission/*.lean "$copy/Submission/"
  digest=$(cd "$copy" && sha256sum Submission.lean Submission/*.lean | sha256sum | cut -d' ' -f1)
  [[ $digest == 9cc51119d9e865c569e6d2043e1e2b5b63cc199b27fdfc4ea8a212ee8eac939d ]] || {
    echo 'Submission sources differ from the reviewed proof.' >&2; exit 2;
  }
  bash targets/judge.sh --expect "$pin" "$copy"
  jq '.report | {compare_statements, check_axioms, kernel_reports}' "$copy/.judge/report.json"
  cp "$here/Inspect.lean" "$copy/"
  bash targets/lean.sh "$copy" Inspect.lean
fi
cp "$here/Checks.lean" "$copy/"
bash targets/lean.sh "$copy" Checks.lean
