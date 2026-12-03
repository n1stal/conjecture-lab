#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mods="SmellsCore FacetElim FacetData QuantumReal QuantumInstance QuantumComplex QuantumUnrestricted FacetGeometry BellTrees BellTreeRunner BellAlgebra BellCertificate OrdinaryBounds OrdinaryFacet InfiniteCore InfiniteSeeds InfiniteWitness InfiniteNormal InfiniteBase InfiniteGeometry InfiniteStage InfiniteProbability InfinitePhysical InfiniteOrdinaryScore InfiniteOrdinaryLift InfiniteOrdinaryBase InfiniteOrdinaryCoords InfiniteOrdinaryGeom"
for f in $mods; do cp "$src/$f.lean" "$build/"; done
cd "$build"
export LEAN_PATH="$build:${LEAN_PATH:-}"
for f in $mods; do
 "${LEAN_BIN:-lean}" -DwarningAsError=true -R . -o "$f.olean" "$f.lean"
 printf 'PASS %-24s %s\n' "$f" "$(sha256sum "$f.lean"|cut -d' ' -f1)"
done
echo '28 of 28 source modules replayed strictly.'
