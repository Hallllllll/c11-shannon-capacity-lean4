#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
search_source="${script_dir}/c9/c9_direct_product_search.py"
output_dir="${OUT_DIR:-${script_dir}/stage3_run/c9}"

mkdir -p "${output_dir}"
set +e
PYTHONHASHSEED=0 /usr/bin/time -v -o "${output_dir}/search.time" \
  python3 -B "${search_source}" \
    --out-dir "${output_dir}" \
    --max-inserts "${MAX_INSERTS:-8}" \
    --max-jobs "${MAX_JOBS:-512}" \
    --pool-cap "${POOL_CAP:-96}" \
    --dfs-budget "${DFS_BUDGET:-30000}" \
    --materialized-checks "${MATERIALIZED_CHECKS:-16}" \
    > "${output_dir}/search.stdout" 2> "${output_dir}/search.stderr"
status=$?
set -e
printf '%s\n' "${status}" > "${output_dir}/search.exit"
printf 'exit=%s\ncandidate=%s\nevidence=%s\n' \
  "${status}" "${output_dir}/c9-candidate.json" "${output_dir}/c9-evidence.json"
exit "${status}"
