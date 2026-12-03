#!/usr/bin/env bash
# Strict fresh replay. Supply LEAN and LEAN_DEPS_PATH for pinned Lean 4.36.0 /
# Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with its dependencies built.
set -euo pipefail
SRC=$(cd "$(dirname "$0")" && pwd)
BASE=/workspace/shared/pnp-78197
LEAN=${LEAN:-$BASE/lean-4.36.0-linux/bin/lean}
LEAN_DEPS_PATH=${LEAN_DEPS_PATH:-$(printf '%s\n' "$BASE"/repo/lean/.lake/packages/*/.lake/build/lib/lean | paste -sd:)}
OUT=$(mktemp -d "${TMPDIR:-/tmp}/eb-pauli-replay.XXXXXX")
trap 'rm -rf "$OUT"' EXIT
while read -r m; do cp "$SRC/$m.lean" "$OUT/"; done < "$SRC/modules.txt"
cd "$OUT"
export LEAN_PATH="$OUT:$LEAN_DEPS_PATH"
"$LEAN" --version
while read -r m; do
  echo "=== $m ==="
  nice -n 7 "$LEAN" -DwarningAsError=true -o "$m.olean" "$m.lean"
done < "$SRC/modules.txt"
echo 'PASS clean strict replay'
