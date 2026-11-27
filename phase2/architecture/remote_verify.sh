#!/usr/bin/env bash
# Run in the phase-specific remote tmux session, with externally supplied CPU affinity.
set -euo pipefail
export LC_ALL=C
stage=$1
python=$(realpath "$(dirname "$0")/../verification")
cd "$stage"
mkdir -p logs
project=$(realpath project)
evidence=$(realpath logs)
trap 'echo $? > "$evidence/validation.exit"' EXIT
run() {
  local label=$1
  shift
  /usr/bin/time -v -o "$evidence/$label.time" "$@" > "$evidence/$label.log" 2>&1
}
cd "$project"
if [[ -f ../incumbent.json ]]; then
  reference=(--baseline ../incumbent.json --baseline-sha256 "$(cat ../incumbent.sha256)")
else
  reference=()
fi
run verify python3 -I -B "$python/verify.py" certificate.json "${reference[@]}"
run audit_verify python3 -I -B "$python/audit_verify.py" certificate.json "${reference[@]}"
if [[ -e .lake/build ]]; then
  echo 'Expected a fresh project build directory' >&2
  exit 2
fi
mkdir -p .lake
: "${PHASE2_PACKAGES:?Set the directory containing the pinned downloaded Lake packages}"
ln -s "$PHASE2_PACKAGES" .lake/packages
run build lake build
run axioms lake env lean Main.lean
find . -path './.lake' -prune -o -name '*.lean' -type f -print | sort > "$evidence/modules.txt"
check_one() {
  local src=$1 module
  module=${src#./}
  module=${module%.lean}
  module=${module//\//.}
  run "check-$module" lake env leanchecker --verbose "$module"
}
if [[ ${KERNEL_JOBS:-1} == 1 ]]; then
  while IFS= read -r src; do check_one "$src"; done < "$evidence/modules.txt"
else
  export evidence
  export -f run check_one
  /usr/bin/time -v -o "$evidence/kernel-group.time" xargs -d '\n' -n1 -P "$KERNEL_JOBS" \
    bash -c 'check_one "$1"' -- < "$evidence/modules.txt"
fi
