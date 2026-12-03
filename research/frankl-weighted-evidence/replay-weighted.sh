#!/bin/sh
set -eu
# Run inside an existing Lean 4.36/Mathlib environment: lake env sh replay-weighted.sh
# Or set LEAN to the installed Lean binary and LEAN_PATH to its Mathlib dependencies.
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -f "$out"/*.olean; rmdir "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for f in LayersWF ProductWF WeightedProductWF FranklEquivalenceWF; do
  "${LEAN:-lean}" --root="$here" -DwarningAsError=true -o "$out/$f.olean" "$here/$f.lean"
done
