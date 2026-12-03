#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -f "$out"/*.olean; rmdir "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for f in LayersWF ProductWF WeightedProductWF FranklEquivalenceWF UniformGeneratingMomentsWF JoinImageCoreWF JoinImageUpperWF GeoBranchRealizationWF GeoBranchCountsWF GeoBranchAmplifyWF PermutationCountWF BranchRealizationWF BranchCountsWF BranchAmplifyWF UpperCrossWF GeoMarkerWF GeoSwapWF UniformGeneratingCoreWF GeoFrequencyWF UniformGeneratingReductionWF BalancedGeneratorUpperWF; do
  "${LEAN:-lean}" --root="$here" -DwarningAsError=true -o "$out/$f.olean" "$here/$f.lean"
done
