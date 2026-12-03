#!/usr/bin/env bash
set -eu -o pipefail
cd -- "$(dirname -- "$0")"
lake update
lake exe cache get
out=.lake/build/lib/lean
mkdir -p "$out"
for m in CornerScalar CornerPhysics CornerBell CornerGeneral FacetBridge AntipodalHessian PairTangent TieContrast TwoSupport SupportPacking SupportPackingBridge Parallelogram CutDominance FacetCut Leverage LeverageRank LeverageSubspace GraphLeverage FixedRootLeverage OneVertexFrustration PairedForcing StrictLeverage; do
  lake env lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
