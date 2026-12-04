#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
# Run `lake exe cache get` first when using a new checkout.
# The pinned lake-manifest.json and lean-toolchain specify all dependencies.
lake env bash -c '
  set -euo pipefail
  cd lean
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  while IFS= read -r mod; do
    printf "CHECK %s %s\n" "$mod" "$(sha256sum "$mod.lean" | awk '\''{print $1}'\'')"
    lean -DwarningAsError=true -j1 -M"${LEAN_MEM_MB:-1400}" -R . -o "$mod.olean" "$mod.lean"
  done < MODULES.txt
'
