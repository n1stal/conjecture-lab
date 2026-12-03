#!/usr/bin/env bash
# Run after "lake update" and "lake exe cache get" from this source directory.
# The Lean toolchain and Mathlib revision are pinned in lean-toolchain/lakefile.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
while IFS= read -r m; do
  echo "CHECK $m $(sha256sum "$m.lean")"
  lean -j1 -DwarningAsError=true -R . -o "$m.olean" "$m.lean"
done < MODULES.txt
