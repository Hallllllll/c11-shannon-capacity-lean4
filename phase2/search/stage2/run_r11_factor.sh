#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
candidate="${CANDIDATE:-${script_dir}/../../stage1/candidate.json}"
output_dir="${OUT_DIR:-${script_dir}/stage2_run}"

half_limit="${HALF_LIMIT:-128}"
pair_limit="${PAIR_LIMIT:-200}"
max_removals="${MAX_SEED_REMOVALS:-2}"
neighborhood_limit="${NEIGHBORHOOD_LIMIT:-64}"
pool_limit="${POOL_LIMIT:-48}"
max_additions="${MAX_ADDITIONS:-2}"
dfs_budget="${DFS_BUDGET:-2000}"

mkdir -p "${output_dir}"

set +e
(
  cd "${output_dir}"
  /usr/bin/time -v -o search.time \
    python3 -B "${script_dir}/r11_factor_search.py" "${candidate}" \
      --out-dir "${output_dir}" \
      --half-limit "${half_limit}" \
      --pair-limit "${pair_limit}" \
      --max-seed-removals "${max_removals}" \
      --neighborhood-limit "${neighborhood_limit}" \
      --pool-limit "${pool_limit}" \
      --max-additions "${max_additions}" \
      --dfs-budget "${dfs_budget}" \
      > search.stdout 2> search.stderr
)
status=$?
set -e
printf '%s\n' "${status}" > "${output_dir}/search.exit"
printf 'exit=%s\nsummary=%s\ncandidate=%s\n' \
  "${status}" "${output_dir}/r11-summary.json" "${output_dir}/r11-candidate.json"
exit "${status}"
