#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
certificate="${CERTIFICATE:-${script_dir}/data/C13_d522.json}"
base_input="${BASE_INPUT:-${script_dir}/data/BPZ_C13.json}"
output_dir="${OUT_DIR:-${script_dir}/stage3_run/c13}"

mkdir -p "${output_dir}"
set +e
/usr/bin/time -v -o "${output_dir}/search.time" \
  python3 -B "${script_dir}/c13_blocker_search.py" \
    --certificate "${certificate}" \
    --base-input "${base_input}" \
    --out-dir "${output_dir}" \
    --max-rounds "${MAX_ROUNDS:-2}" \
    --max-blockers "${MAX_BLOCKERS:-2}" \
    --max-insertions "${MAX_INSERTIONS:-3}" \
    --max-candidates-per-label "${MAX_CANDIDATES_PER_LABEL:-48}" \
    --max-jobs-per-node "${MAX_JOBS_PER_NODE:-128}" \
    --max-root-evals-per-node "${MAX_ROOT_EVALS_PER_NODE:-32}" \
    --dfs-budget "${DFS_BUDGET:-1000}" \
    --beam-width "${BEAM_WIDTH:-3}" \
    --exhaustive-limit "${EXHAUSTIVE_LIMIT:-5000}" \
    --mutation-bases "${MUTATION_BASES:-24}" \
    --mutation-width "${MUTATION_WIDTH:-2}" \
    > "${output_dir}/search.stdout" 2> "${output_dir}/search.stderr"
status=$?
set -e
printf '%s\n' "${status}" > "${output_dir}/search.exit"
printf 'exit=%s\ncandidate=%s\nevidence=%s\n' \
  "${status}" "${output_dir}/c13-candidate.json" "${output_dir}/c13-evidence.json"
exit "${status}"
