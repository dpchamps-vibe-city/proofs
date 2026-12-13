#!/usr/bin/env bash
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
export GIT_TERMINAL_PROMPT=0

fetch() (
  local name=$1 url=$2 revision=$3 dest staging
  dest="$root/$name"
  if [[ -e "$dest" || -L "$dest" ]]; then
    if [[ ! -d "$dest/.git" ]] ||
       [[ $(git -C "$dest" rev-parse --verify HEAD) != "$revision" ]] ||
       [[ -n $(git -C "$dest" status --porcelain) ]]; then
      printf 'Refusing to replace %s: expected a clean checkout at %s\n' "$dest" "$revision" >&2
      return 1
    fi
  else
    staging=$(mktemp -d "$root/.fetch.XXXXXXXX")
    trap 'rm -rf -- "$staging"' EXIT
    git -C "$staging" init --quiet
    git -C "$staging" remote add origin "$url"
    git -C "$staging" fetch --quiet --depth=1 --no-tags origin "$revision"
    git -C "$staging" checkout --quiet --detach "$revision"
    mv -T -- "$staging" "$dest"
  fi
  printf '%s %s\n' "$name" "$revision"
)

fetch putnambench https://github.com/trishullab/PutnamBench.git 5fb50bbcdc24954889e571005dee91c199384360
fetch lean-eval https://github.com/leanprover/lean-eval.git 063acb7e9c63ae1c1a6b40fcecd58c5406796994
