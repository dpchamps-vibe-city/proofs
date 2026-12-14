#!/usr/bin/env bash
# Sync the Tronci and Statman–Barendregt workspaces from the shared proof library.
set -euo pipefail
shopt -s dotglob globstar nullglob

workspaces=(
  tronci_storage_implies_discriminator
  tronci_storage_successor_implies_full_adequacy
  tronci_storage_iff_quotation
  tronci_adequacy_implies_storage
  tronci_nonadequate_numeral_system
  tronci_krivine_of_proper
  tronci_krivine_storage_implies_adequacy
  sb_storage_equivalences
  sb_quotation_implies_separable
  sb_separable_implies_delta
  sb_delta_implies_separable
  sb_separable_implies_adequate
  sb_adequate_implies_separable
  sb_delta_implies_storage
  sb_delta_without_storage
  sb_delta_implies_separable_unconditional
  sb_delta_without_separation
  sb_storage_without_enumeration
  sb_enumeration_without_delta
  sb_separable_without_storage
  sb_classification
  sb_profiles
)

case "$#:${1:-}" in
  0:) mode=sync ;;
  1:--check) mode=check ;;
  *) echo "Usage: $0 [--check]" >&2; exit 2 ;;
esac

proofs=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
base=$(cd -- "$proofs/../.." && pwd -P)
canonical=$proofs/Tronci
export ELAN_TOOLCHAIN
ELAN_TOOLCHAIN=$(<"$base/../../lean-toolchain")
export LEAN_SRC_PATH=$canonical
# The parser must resolve external imports too, but collect only copies canonical helpers.
packages=${JUDGE_PACKAGES:-$base/../../smoke-tests/.lake/packages}
for package in "$packages"/*/; do
  LEAN_SRC_PATH+=":${package%/}"
done

collect() {
  local deps dep rel
  # Use Lean's import parser, resolving helper imports only against the canonical tree.
  deps=$(lean --src-deps "$1")
  while IFS= read -r dep; do
    [[ $dep == "$canonical/Submission/"*.lean ]] || continue
    rel=${dep#"$canonical/Submission/"}
    if [[ $rel == */* || ! -f $dep || -L $dep ]]; then
      echo "sync.sh: expected a canonical source file at $dep (library is flat)" >&2
      return 1
    fi
    [[ ${needed[$rel]:-} ]] && continue
    needed[$rel]=1
    collect "$dep"
  done <<< "$deps"
}

status=0
mismatch() {
  printf 'sync.sh: %s: %s\n' "$1" "$2" >&2
  status=1
}

sync_workspace() {
  local name=$1 ws=$base/$1 dest=$base/$1/Submission path rel
  local -A needed=()
  collect "$ws/Submission.lean"
  if [[ -L $dest || ( -e $dest && ! -d $dest ) ]]; then
    mismatch "$name" 'Submission must be a physical directory'
    return
  fi
  # A starter with no Submission.* imports has no tracked Submission/ directory.
  if [[ ! -d $dest && ${#needed[@]} == 0 ]]; then
    return 0
  fi
  if [[ $mode == sync ]]; then
    mkdir -p -- "$dest"
  elif [[ ! -d $dest ]]; then
    mismatch "$name" 'missing Submission directory'
  fi

  for rel in "${!needed[@]}"; do
    path=$dest/$rel
    if [[ -f $path && ! -L $path ]] && cmp -s -- "$canonical/Submission/$rel" "$path"; then
      continue
    fi
    if [[ $mode == check ]]; then
      mismatch "$name/Submission/$rel" 'missing, not a physical file, or differs from canonical'
    else
      cp -T --remove-destination -- "$canonical/Submission/$rel" "$path"
      rm -f -- "${path%.lean}.olean"
    fi
  done

  for path in "$dest"/**/*.lean; do
    [[ -d $path && ! -L $path ]] && continue
    rel=${path#"$dest/"}
    [[ ${needed[$rel]:-} ]] && continue
    if [[ $mode == check ]]; then
      mismatch "$name/Submission/$rel" 'outside the import closure'
    else
      rm -f -- "$path"
    fi
  done
  if [[ $mode == sync ]]; then
    for path in "$dest"/**/*.olean; do
      [[ -d $path && ! -L $path ]] && continue
      rel=${path#"$dest/"}
      [[ ${needed[${rel%.olean}.lean]:-} ]] || rm -f -- "$path"
    done
  fi
}

for name in "${workspaces[@]}"; do
  sync_workspace "$name"
done
exit "$status"
