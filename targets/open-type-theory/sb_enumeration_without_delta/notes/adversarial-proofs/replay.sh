#!/usr/bin/env bash
# Run with bash. Set TMPDIR to a scratch directory; --judge also rechecks the submission.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
proof=$(cd "$here/../.." && pwd -P)
cd "$proof/../../.."
work=$(mktemp -d "${TMPDIR:-/tmp}/sb-enum-review.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export TMPDIR="$work"
copy="$work/${proof##*/}"
mkdir -p "$copy"/{Support,Submission}
cp "$proof"/{Challenge.lean,config.json,Submission.lean} "$copy/"
cp -L "$proof"/Support/*.lean "$copy/Support/"
cp "$proof"/Submission/*.lean "$copy/Submission/"

pin=02bc97d2a06a85174e56542b6765e4b6eefd170890de8fb94a7e2530035cd6a5
manifest=$(cd "$copy"; export LC_ALL=C; sha256sum Submission.lean Submission/*.lean | sha256sum)
[[ ${manifest%% *} == a4a79f167763ef65ca39b9a015350613fec7e7680e8dd948b6791ad84249dd5b ]] || {
  echo 'Submission differs from the reviewed sources' >&2; exit 2;
}
if [[ ${1:-} == --judge ]]; then
  bash targets/judge.sh --expect "$pin" "$copy"
  jq '.report | {compare_statements, check_axioms, kernel_reports}' "$copy/.judge/report.json"
else
  [[ $(bash targets/judge.sh --pin "$copy" 2>/dev/null) == "$pin" ]] || {
    echo 'Trusted inputs differ from the reviewed pin' >&2; exit 2;
  }
fi

# These files are not part of either judged export.
cp "$here"/{Checks,Payload,Audit}.lean "$copy/"
bash targets/lean.sh "$copy" Checks.lean
bash targets/lean.sh "$copy" Payload.lean
bash targets/lean.sh "$copy" Audit.lean
