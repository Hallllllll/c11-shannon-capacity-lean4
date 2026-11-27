#!/usr/bin/env bash
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
archive="${PACK_OUT:-${script_dir}/shannon-stage1-code-data.tar.gz}"

tar \
  --exclude='build' \
  --exclude='stage1_run' \
  --exclude='shannon-stage1-code-data.tar.gz' \
  --exclude='shannon-stage1-code-data.tar.gz.sha256' \
  -C "${script_dir}" \
  -czf "${archive}" \
  .

(cd "$(dirname "${archive}")" && sha256sum "$(basename "${archive}")" > \
  "$(basename "${archive}").sha256")

printf 'archive: %s\n' "${archive}"
printf 'sha256: %s.sha256\n' "${archive}"
