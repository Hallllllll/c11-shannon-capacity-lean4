#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
export LC_ALL=C
manifest=measurements/final/sources.sha256
# The Phase 2 directory contains separate Lake projects with their own manifests.
sources=$(find . \( -name .git -o -name .lake -o -path './phase2' \) -prune -o -type f -name '*.lean' -print | sort)
expected=$(cut -c67- "$manifest" | sort)
if [[ "$sources" != "$expected" || $(wc -l < "$manifest") -ne 20 ]]; then
  echo 'Expected exactly the 20 Lean source paths listed in the source manifest.' >&2
  exit 1
fi
sha256sum --check "$manifest"
while IFS= read -r source; do
  module=${source#./}
  module=${module%.lean}
  module=${module//\//.}
  lake env leanchecker --verbose "$module"
done <<< "$sources"
