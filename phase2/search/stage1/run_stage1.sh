#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
certificate="${CERT:-${script_dir}/data/c11.json}"
output_dir="${OUT_DIR:-${script_dir}/stage1_run}"
binary="${BINARY:-${script_dir}/build/stage1_search}"
cxx="${CXX:-g++}"

jobs="${JOBS:-12}"
max_rounds="${MAX_ROUNDS:-1}"
max_k="${MAX_K:-4}"
job_node_budget="${JOB_NODE_BUDGET:-1200}"
max_jobs_per_node="${MAX_JOBS_PER_NODE:-192}"
max_root_evals_per_node="${MAX_ROOT_EVALS_PER_NODE:-96}"
max_candidates_per_label="${MAX_CANDIDATES_PER_LABEL:-96}"
beam_width="${BEAM_WIDTH:-4}"
retype_width="${RETYPE_WIDTH:-4}"
max_automorphisms="${MAX_AUTOMORPHISMS:-32}"

if [[ ! -f "${certificate}" ]]; then
  printf 'certificate not found: %s\n' "${certificate}" >&2
  exit 2
fi

mkdir -p "$(dirname "${binary}")" "${output_dir}"

"${cxx}" \
  -O3 \
  -DNDEBUG \
  -std=c++20 \
  -fopenmp \
  "${script_dir}/stage1_search.cpp" \
  -o "${binary}"

OMP_NUM_THREADS="${jobs}" "${binary}" \
  --certificate "${certificate}" \
  --jobs "${jobs}" \
  --max-rounds "${max_rounds}" \
  --max-k "${max_k}" \
  --job-node-budget "${job_node_budget}" \
  --max-jobs-per-node "${max_jobs_per_node}" \
  --max-root-evals-per-node "${max_root_evals_per_node}" \
  --max-candidates-per-label "${max_candidates_per_label}" \
  --beam-width "${beam_width}" \
  --retype-width "${retype_width}" \
  --max-automorphisms "${max_automorphisms}" \
  --evidence-out "${output_dir}/stage1-evidence.json" \
  --edits-out "${output_dir}/candidate-edits.json" \
  --certificate-out "${output_dir}/c11-candidate.json"

if [[ -n "${VERIFY_PY:-}" ]]; then
  python3 -I -B "${VERIFY_PY}" "${output_dir}/c11-candidate.json"
fi

printf 'outputs: %s\n' "${output_dir}"
