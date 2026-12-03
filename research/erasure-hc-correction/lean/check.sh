#!/usr/bin/env bash
set -euo pipefail
ROOT=/workspace/shared/pnp-78197
LEAN=${LEAN:-$ROOT/lean-4.36.0-linux/bin/lean}
DEPS=$(printf '%s:' "$ROOT"/repo/lean/.lake/packages/*/.lake/build/lib/lean)
cd "$(dirname "$0")"
LEAN_PATH="$DEPS" nice -n 7 "$LEAN" -DwarningAsError=true -o ErasureCounterexample.olean ErasureCounterexample.lean
