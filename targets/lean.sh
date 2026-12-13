#!/usr/bin/env bash
# Compile a file in a target workspace with the pinned toolchain and Mathlib, building its
# workspace imports (Support/, Submission/, ...) to .olean first. Fast local check, no Docker;
# the verdict that counts is targets/judge.sh.
# Usage: targets/lean.sh WORKSPACE [FILE]   (FILE defaults to Submission.lean, relative to WORKSPACE)
set -euo pipefail
[[ $# -ge 1 && $# -le 2 ]] || { sed -n '2,6p' "$0" >&2; exit 2; }
ROOT=$(cd "$(dirname "$(readlink -f "${BASH_SOURCE[0]}")")/.." && pwd)
PACKAGES=$(readlink -f "${JUDGE_PACKAGES:-$ROOT/smoke-tests/.lake/packages}")
ws=$(readlink -f "$1")
file=${2:-Submission.lean}
[[ -f $ws/$file ]] || { echo "lean.sh: no $file in $ws" >&2; exit 2; }

export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(cat "$ROOT/lean-toolchain")
LEAN_PATH=$ws LEAN_SRC_PATH=$ws
for d in "$PACKAGES"/*/; do
  d=${d%/}
  [[ -d $d/.lake/build/lib/lean ]] && LEAN_PATH+=":$d/.lake/build/lib/lean" && LEAN_SRC_PATH+=":$d"
done
export LEAN_PATH LEAN_SRC_PATH

declare -A done_ visiting
build() {  # build FILE [deps-only]: compile workspace imports, then FILE itself unless deps-only
  local f=$1 dep
  [[ ${done_[$f]:-} != yes ]] || return 0
  [[ ${visiting[$f]:-} != yes ]] || { echo "lean.sh: cyclic import: $f" >&2; return 1; }
  visiting[$f]=yes
  while IFS= read -r dep; do
    [[ $dep == "$ws"/*.lean ]] && build "$dep"
  done < <(lean --src-deps "$f")
  if [[ ${2:-} != deps-only ]] && [[ ! -f ${f%.lean}.olean || $f -nt ${f%.lean}.olean || -n ${rebuilt:-} ]]; then
    # Shared files are symlinks; name the module from the link's place in the workspace.
    local rel=${f#"$ws"/} real
    real=$(readlink -f "$f")
    lean -DautoImplicit=false --root="${real%/"$rel"}" -o "${f%.lean}.olean" "$f"
    rebuilt=1
  fi
  unset 'visiting[$f]'
  done_[$f]=yes
}
cd "$ws"
build "$ws/$file" deps-only
exec lean -DautoImplicit=false "$file"
