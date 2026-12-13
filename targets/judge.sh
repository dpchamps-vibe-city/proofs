#!/usr/bin/env bash
# Judge proving targets with the runner's checks: a networkless Docker sandbox, leanexport,
# lake comparator (statement + axioms), and both the Lean and NanoDa kernels.
set -euo pipefail

usage() {
  cat >&2 <<'EOF'
Usage: targets/judge.sh [--any] [--expect DIGEST] WORKSPACE...   judge each Submission
       targets/judge.sh --check WORKSPACE...                      validate targets (no proof needed)
       targets/judge.sh --pin WORKSPACE...                        print the trusted-input digest

Judging exits 0 when every WORKSPACE is accepted (with --any: at least one), 1 when not,
and 2 on a usage or infrastructure error or a digest mismatch.
--expect refuses to judge unless the trusted inputs (Challenge.lean, config.json, Support/,
ChallengeDeps.lean, Solution.lean) of all WORKSPACEs hash to DIGEST.
--check exits 0 when every Challenge elaborates and exports and its sorry starter is rejected.
Logs for each workspace go to WORKSPACE/.judge/.
EOF
  exit 2
}
die() { echo "judge: $*" >&2; exit 2; }

ROOT=$(cd "$(dirname "$(readlink -f "${BASH_SOURCE[0]}")")/.." && pwd)
IMAGE=${JUDGE_IMAGE:-proof-harness:numerics-v1}
PACKAGES=$(readlink -f "${JUDGE_PACKAGES:-$ROOT/smoke-tests/.lake/packages}")
MANIFEST=$ROOT/smoke-tests/lake-manifest.json
STEP_SECONDS=${JUDGE_STEP_SECONDS:-300}
AXIOMS='["propext","Quot.sound","Classical.choice"]'
# Extra roots that lake comparator exports in the pinned Lean release (runner/sandbox.py).
EXPORT_ROOTS=(Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor
  Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
  String.mk Char optParam autoParam semiOutParam outParam)

mode=judge any=0 expect=
while [[ $# -gt 0 ]]; do
  case $1 in
    --check) mode=check ;;
    --pin) mode=pin ;;
    --any) any=1 ;;
    --expect) [[ $# -ge 2 ]] || usage; expect=$2; shift ;;
    -h|--help) usage ;;
    --) shift; break ;;
    -*) usage ;;
    *) break ;;
  esac
  shift
done
[[ $# -ge 1 ]] || usage
workspaces=()
for ws in "$@"; do
  [[ -f $ws/config.json && -f $ws/Challenge.lean ]] || die "not a target workspace: $ws"
  workspaces+=("$(readlink -f "$ws")")
done

# Trusted inputs of one workspace, as paths relative to it (symlinks followed, sorted).
trusted_files() {
  (cd "$1" && {
    printf '%s\n' Challenge.lean config.json
    for f in ChallengeDeps.lean Solution.lean; do [[ -f $f ]] && printf '%s\n' "$f"; done
    [[ -d Support ]] && find -L Support -type f -name '*.lean'
  } | LC_ALL=C sort)
}

digest() {
  local ws rel
  for ws in "${workspaces[@]}"; do
    while IFS= read -r rel; do
      printf '%s/%s\t%s\n' "$(basename "$ws")" "$rel" "$(sha256sum < "$ws/$rel" | cut -d' ' -f1)"
    done < <(trusted_files "$ws")
  done | sha256sum | cut -d' ' -f1
}

if [[ $mode == pin ]]; then
  d=$(digest)
  rels=()
  for ws in "${workspaces[@]}"; do rels+=("$(realpath --relative-to="$ROOT" "$ws")"); done
  flags=; [[ ${#rels[@]} -gt 1 ]] && flags='--any '
  echo "$d"
  echo "/task --verify \"bash targets/judge.sh ${flags}--expect $d ${rels[*]}\" Follow skills/ott-prove/SKILL.md on ${rels[*]}" >&2
  exit 0
fi
if [[ -n $expect && $(digest) != "$expect" ]]; then
  die "trusted inputs changed (digest $(digest), expected $expect); refusing to judge"
fi

# Sandbox setup, mirroring runner/run.py and runner/sandbox.py.
command -v docker >/dev/null || die "docker is required"
command -v jq >/dev/null || die "jq is required"
[[ -f $PACKAGES/mathlib/.lake/build/lib/lean/Mathlib.olean ]] ||
  die "Mathlib cache not ready at $PACKAGES; run: python3 runner/run.py prepare"
want=$(jq -r '.packages[] | select(.name == "mathlib") | .rev' "$MANIFEST")
have=$(git -C "$PACKAGES/mathlib" rev-parse HEAD)
[[ $want == "$have" ]] || die "expected Mathlib $want in $PACKAGES, found $have"
SYSROOT=$(cd "$ROOT" && ELAN_TOOLCHAIN=$(cat lean-toolchain) lean --print-prefix)
mapfile -t PKGS < <(jq -r '.packages[].name' "$MANIFEST")
LP=/work SP=/work
for p in "${PKGS[@]}"; do LP+=":/deps/$p/.lake/build/lib/lean"; SP+=":/deps/$p"; done
docker image inspect "$IMAGE" >/dev/null 2>&1 || die "Docker image $IMAGE missing; run: python3 runner/run.py prepare --image-only"

# Build the workspace module graph; prebuilt packages resolve through LEAN_PATH.
read -r -d '' BUILD <<'EOF' || true
declare -A compiled visiting
build() {
    local file="$1" mode="${2:-full}" deps dep
    [[ ${compiled["$file"]:-} != yes ]] || return 0
    if [[ ${visiting["$file"]:-} == yes ]]; then
        printf 'Cyclic workspace import: %s\n' "$file" >&2
        return 1
    fi
    visiting["$file"]=yes
    deps=$(lean --src-deps "$file")
    while IFS= read -r dep; do
        if [[ "$dep" == /work/*.lean ]]; then
            build "$dep"
        fi
    done <<< "$deps"
    if [[ "$mode" == full ]]; then
        lean -DautoImplicit=false -o "${file%.lean}.olean" "$file"
    fi
    unset 'visiting[$file]'
    compiled["$file"]=yes
}
mod=$1; shift
build "/work/$mod.lean" full >&2
exec leanexport "$mod" -- "$@"
EOF

# drun WORKDIR WRITABLE DEPS ARGS... : one disposable, networkless, read-only container.
drun() {
  local work=$1 rw=$2 deps=$3 name rc=0
  shift 3
  name=judge-$(od -An -N8 -tx1 /dev/urandom | tr -d ' \n')
  local args=(docker run --rm --init --pull=never --network=none --read-only --cap-drop=ALL
    --security-opt=no-new-privileges --user "$(id -u):$(id -g)" --pids-limit=128 --cpus=2
    --memory=4g --memory-swap=4g --log-driver=none --ulimit fsize=67108864:67108864
    --tmpfs /tmp:rw,nosuid,nodev,size=256m --env HOME=/tmp
    --env PATH=/usr/local/bin:/usr/bin:/bin:/lean/bin --env LEAN_NUM_THREADS=2
    --env OPENBLAS_NUM_THREADS=2 --env OMP_NUM_THREADS=2 --workdir /work
    --mount "type=bind,source=$SYSROOT,target=/lean,readonly"
    --mount "type=bind,source=$work,target=/work$([[ $rw == 1 ]] || echo ,readonly)")
  [[ $deps == 1 ]] && args+=(--mount "type=bind,source=$PACKAGES,target=/deps,readonly"
    --env "LEAN_PATH=$LP" --env "LEAN_SRC_PATH=$SP")
  timeout --kill-after=5 "$STEP_SECONDS" "${args[@]}" --name "$name" "$IMAGE" "$@" || rc=$?
  if [[ $rc == 124 || $rc == 137 ]]; then docker rm -f "$name" >/dev/null 2>&1 || true; fi
  return "$rc"
}

# copy_lean SRC DEST DIR [-L]: copy DIR/**/*.lean from SRC to DEST (-L follows symlinks).
copy_lean() {
  local src=$1 dest=$2 dir=$3 follow=${4:-} rel
  [[ -d $src/$dir ]] || return 0
  while IFS= read -r rel; do
    install -D -m 0644 "$src/$rel" "$dest/$rel"
  done < <(cd "$src" && find $follow "$dir" -type f -name '*.lean')
}

# judge_one WS SUBMISSION_FILE : print one verdict line; return 0 accepted, 1 rejected, 2 error.
judge_one() {
  local ws=$1 subfile=$2 tmp logs module=Submission rc=0 reason name
  name=$(basename "$ws")
  logs=$ws/.judge
  rm -rf "$logs" && mkdir -p "$logs"
  tmp=$(mktemp -d)
  trap 'rm -rf "$tmp"' RETURN
  mkdir -p "$tmp/challenge" "$tmp/submission" "$tmp/judge"

  local thms defs axs targets
  thms=$(jq -c '.theorem_names // []' "$ws/config.json")
  defs=$(jq -c '.definition_names // []' "$ws/config.json")
  axs=$(jq -c --argjson d "$AXIOMS" '.permitted_axioms // $d' "$ws/config.json")
  [[ $(jq -n --argjson t "$thms" --argjson d "$defs" '($t + $d) | length') -gt 0 ]] ||
    { echo "ERROR    $name (config.json lists no targets)"; return 2; }
  mapfile -t targets < <(jq -nr --argjson t "$thms" --argjson d "$defs" --argjson a "$axs" \
    '$t + $d + $a | .[]'; printf '%s\n' "${EXPORT_ROOTS[@]}")
  mapfile -t targets < <(printf '%s\n' "${targets[@]}" | awk '!seen[$0]++')

  # Challenge: trusted statement and definitions only.
  cp "$ws/Challenge.lean" "$tmp/challenge/"
  [[ -f $ws/ChallengeDeps.lean ]] && cp "$ws/ChallengeDeps.lean" "$tmp/challenge/"
  copy_lean "$ws" "$tmp/challenge" Support -L
  drun "$tmp/challenge" 1 1 /bin/bash -ec "$BUILD" export Challenge "${targets[@]}" \
    > "$tmp/judge/Challenge.ndjson" 2> "$logs/challenge.log" || rc=$?
  if [[ $rc != 0 ]]; then
    echo "ERROR    $name (Challenge failed to elaborate/export, rc=$rc; see $logs/challenge.log)"
    return 2
  fi

  # Submission: the solver's files, then trusted files over them.
  cp "$subfile" "$tmp/submission/Submission.lean"
  copy_lean "$ws" "$tmp/submission" Submission
  [[ -f $ws/ChallengeDeps.lean ]] && cp "$ws/ChallengeDeps.lean" "$tmp/submission/"
  copy_lean "$ws" "$tmp/submission" Support -L
  if [[ -f $ws/Solution.lean ]]; then cp "$ws/Solution.lean" "$tmp/submission/"; module=Solution; fi
  drun "$tmp/submission" 1 1 /bin/bash -ec "$BUILD" export "$module" "${targets[@]}" \
    > "$tmp/judge/Submission.ndjson" 2> "$logs/build.log" || rc=$?
  if [[ $rc == 1 ]]; then
    echo "REJECTED $name (submission_build_or_export; see $logs/build.log)"; return 1
  elif [[ $rc != 0 ]]; then
    echo "ERROR    $name (submission build/export rc=$rc; see $logs/build.log)"; return 2
  fi

  jq -n --arg m "$module" --argjson t "$thms" --argjson d "$defs" --argjson a "$axs" \
    '{challenge_module: "Challenge", solution_module: $m, theorem_names: $t,
      definition_names: $d, permitted_axioms: $a,
      external_kernels: {nanoda: ["/lean/bin/nanoda_bin"]}}' > "$tmp/judge/config.json"
  drun "$tmp/judge" 0 0 lake comparator --json --config /work/config.json \
    --challenge-from-export /work/Challenge.ndjson --solution-from-export /work/Submission.ndjson \
    --inadvisably-no-sandbox > "$logs/report.json" 2> "$logs/judge.log" || rc=$?
  if [[ $rc == 0 ]] && jq -e '.judgement == "accepted"
      and .report.kernel_reports["Lean default"].judgement == "success"
      and .report.kernel_reports.nanoda.judgement == "success"' "$logs/report.json" >/dev/null 2>&1; then
    echo "ACCEPTED $name"; return 0
  elif [[ $rc == 1 ]] && jq -e '.judgement == "failure"' "$logs/report.json" >/dev/null 2>&1; then
    reason=$(jq -r '[("compare_statements", "check_axioms") as $k
      | select(.report[$k].judgement == "failure") | $k] | first // "kernel_check"' "$logs/report.json")
    echo "REJECTED $name ($reason; see $logs/report.json)"; return 1
  fi
  echo "ERROR    $name (unexpected judge result rc=$rc; see $logs/judge.log)"; return 2
}

accepted=0 errors=0 total=${#workspaces[@]}
for ws in "${workspaces[@]}"; do
  rc=0
  if [[ $mode == check ]]; then
    if [[ -d $ws/Support ]] && grep -Rqw sorry -- "$ws/Support"; then
      echo "ERROR    $(basename "$ws") (Support/ mentions sorry; trusted files must be fully proved)"
      errors=$((errors + 1)); continue
    fi
    out=$(judge_one "$ws" "$ws/Challenge.lean") || rc=$?
    if [[ $rc == 1 && $out == *"(check_axioms;"* ]]; then
      echo "CHECKED  $(basename "$ws") (Challenge exports; sorry starter rejected at check_axioms)"
      accepted=$((accepted + 1))
    else
      echo "ERROR    $(basename "$ws") (check failed: $out)"; errors=$((errors + 1))
    fi
  else
    judge_one "$ws" "$ws/Submission.lean" || rc=$?
    case $rc in 0) accepted=$((accepted + 1)) ;; 2) errors=$((errors + 1)) ;; esac
  fi
done

if [[ $mode == judge && $any == 1 ]]; then
  [[ $accepted -gt 0 ]] && exit 0
  [[ $errors -gt 0 ]] && exit 2
  exit 1
fi
[[ $accepted == "$total" ]] && exit 0
[[ $errors -gt 0 ]] && exit 2
exit 1
