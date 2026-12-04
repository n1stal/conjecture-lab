#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
# In a new checkout, use the pinned lake-manifest and run lake exe cache get.
# Run only the listed exact source modules (all portable module headers).
lake env bash -c '
  set -euo pipefail
  cd lean
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  while IFS= read -r mod; do
    printf "CHECK %s " "$mod"
    sha256sum "$mod.lean"
    lean -DwarningAsError=true -j1 -M"${LEAN_MEM_MB:-2500}" -R . -o "$mod.olean" "$mod.lean"
  done < ../MODULES-COMBINED.txt
'
