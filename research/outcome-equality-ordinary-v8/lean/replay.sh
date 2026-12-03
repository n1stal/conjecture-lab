#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN=${LEAN:-/workspace/shared/pnp-78197/lean-4.36.0-linux/bin/lean}
MATHLIB_PATH=${MATHLIB_PATH:-$(printf '%s\n' /workspace/shared/pnp-78197/repo/lean/.lake/packages/*/.lake/build/lib/lean | paste -sd:)}
export LEAN_PATH="$PWD:$MATHLIB_PATH"
mkdir -p ../logs
"$LEAN" --version
while read -r m; do
  printf 'CHECK %s ' "$m"
  sha256sum "$m.lean"
  # A single compilation process. Wait until enough RAM if this is a shared machine.
  if test -r /proc/meminfo; then
    while test "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -lt 4194304; do sleep 15; done
  fi
  if ! nice -n12 "$LEAN" -DwarningAsError=true -R . -o "$m.olean" "$m.lean" > "../logs/$m.log" 2>&1; then cat "../logs/$m.log"; exit 1; fi
  cat "../logs/$m.log"
  printf 'PASS %s\n' "$m"
done < MODULES.txt
date -u
