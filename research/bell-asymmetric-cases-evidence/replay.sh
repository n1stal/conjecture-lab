#!/usr/bin/env bash
set -eu -o pipefail
cd -- "$(dirname -- "$0")"
lake update
lake exe cache get
out=.lake/build/lib/lean
mkdir -p "$out"
for m in CornerScalar CornerPhysics CornerBell CornerGeneral FacetBridge AntipodalHessian PairTangent TieContrast TwoSupport SupportPacking SupportPackingBridge ThreeProfilePacking ThreeBinaryAllOutputs TwoArbitraryOutputs; do
  lake env lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
