#!/bin/sh
set -eu
# lake env sh replay.sh, or set LEAN and LEAN_PATH to pinned installed versions.
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -f "$out"/*.olean; rmdir "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for f in LayersWF ProductWF WeightedProductWF FranklEquivalenceWF JoinImageCoreWF JoinImageUpperWF GeoBranchRealizationWF GeoBranchCountsWF GeoBranchAmplifyWF PermutationCountWF BranchRealizationWF BranchCountsWF BranchAmplifyWF UpperCrossWF GeoMarkerWF GeoSwapWF GeoFrequencyWF; do
  "${LEAN:-lean}" --root="$here" -DwarningAsError=true -o "$out/$f.olean" "$here/$f.lean"
done
