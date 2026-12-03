#!/usr/bin/env bash
# Replay source-only proofs with Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
set -euo pipefail
SRC=$(cd "$(dirname "$0")" && pwd)
: "${LEAN:=lean}"
: "${LEAN_DEPS_PATH:?Provide colon-separated built library directories for the pinned Mathlib dependency graph}"
TMP=$(mktemp -d "${TMPDIR:-/tmp}/erasure-hc.XXXXXX")
trap 'rm -rf "$TMP"' EXIT
cp "$SRC"/{ErasureCounterexample,FullStatement}.lean "$TMP/"
cd "$TMP"
"$LEAN" --version
for m in ErasureCounterexample FullStatement; do
  echo "=== $m ==="
  LEAN_PATH="$TMP:$LEAN_DEPS_PATH" nice -n7 "$LEAN" -DwarningAsError=true -o "$m.olean" "$m.lean"
done
echo 'PASS exact full source theorem refutation (both modules, strict)'
