#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"
# First, using the pinned manifest and Lean version, fetch Mathlib's cache:
#   lake exe cache get
# If necessary, build a specifically missing pinned dependency.
# An isolated source-only replay of the exact modules follows.
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp lean/*.lean "$tmp/"
cp MODULES.txt "$tmp/"
export SAME_ORDER_REPLAY="$tmp"
lake env bash -c '
  set -euo pipefail
  cd "$SAME_ORDER_REPLAY"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  while IFS= read -r mod; do
    printf "CHECK %s " "$mod"
    sha256sum "$mod.lean"
    lean -DwarningAsError=true -j1 -M2500 -R . -o "$mod.olean" "$mod.lean"
    sha256sum "$mod.olean"
  done < MODULES.txt
'
