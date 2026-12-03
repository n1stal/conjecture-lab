#!/usr/bin/env bash
# Strict replay in a directory initially containing no project object files.
set -euo pipefail
SRC=$(cd "$(dirname "$0")" && pwd)
B=$(mktemp -d)
trap 'rm -rf -- "$B"' EXIT
mods=(SmellsCore FacetElim FacetData FacetGeometry QuantumReal QuantumInstance QuantumComplex QuantumUnrestricted Result BellTrees BellTreeRunner BellAlgebra BellCertificate OrdinaryBounds OrdinaryFacet FullResult PublicModel Solution)
for m in "${mods[@]}"; do cp "$SRC/$m.lean" "$B/"; done
cd "$B"
export LEAN_PATH="$B${LEAN_PATH:+:$LEAN_PATH}"
for m in "${mods[@]}"; do
  "${LEAN_BIN:-lean}" -DwarningAsError=true -R . -o "$m.olean" "$m.lean"
  printf 'PASS %-20s %s\n' "$m" "$(sha256sum "$m.lean" | cut -f1 -d' ')"
done
echo '18 of 18 proof/model modules passed. Challenge.lean contains one intentionally unproved statement and is not a premise of Solution.'
