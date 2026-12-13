#!/usr/bin/env bash
# Pass an existing disposable scratch directory. No builds or logs in the checkout.
set -euo pipefail
[[ $# == 1 && -d $1 ]] || { echo "usage: bash $0 SCRATCH_DIR" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd -P)
target=$(cd "$here/../.." && pwd -P)
root=$(cd "$target/../../.." && pwd -P)
scratch=$(cd "$1" && pwd -P)
tmp=$(mktemp -d "$scratch/adequacy-review.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
export TMPDIR="$tmp"
copy="$tmp/${target##*/}"
mkdir -p "$copy/Support" "$copy/Submission"
cp -L "$target/Challenge.lean" "$target/config.json" "$target/Submission.lean" "$copy/"
cp -L "$target/Support/"*.lean "$copy/Support/"
cp -L "$target/Submission/"*.lean "$copy/Submission/"

# These identify the reviewed solution, *not* the independent trusted-input pin.
(cd "$copy" && sha256sum -c - <<'HASHES'
514952e4f4906ec7b3c8ca4d4d24d1877dee0993b735d4f0619a51cebf43c614  Submission.lean
ded478ee82caea6f164da8337012638885d9f037923b38f86c9c2e7f261a1d01  Submission/CountDown.lean
HASHES
)
cd "$root"
pin=968433a1cff4c198a6739fc9072f7994ef6939f677c29c6b8b98d1a262dfc37c
bash targets/judge.sh --expect "$pin" "$copy"
jq '.report | {compare_statements, check_axioms, kernel_reports}' "$copy/.judge/report.json"

# Only now introduce the review files. Checks imports no submission code.
cp "$here/Checks.lean" "$here/Audit.lean" "$copy/"
bash targets/lean.sh "$copy" Checks.lean
bash targets/lean.sh "$copy" Audit.lean
