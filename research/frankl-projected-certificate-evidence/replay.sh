#!/bin/sh
set -eu
# Run through the pinned Mathlib project: lake env sh replay.sh
# Or set LEAN and LEAN_PATH to the exact installed Lean/Mathlib versions.
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -f "$out"/*.olean; rmdir "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
for f in LayersWF ProductWF WeightedProductWF FranklEquivalenceWF JoinImageCoreWF JoinImageUpperWF BranchRealizationWF BranchCountsWF BranchAmplifyWF UpperCrossWF JoinImageMarkedWF ProfileSamplingWF MixtureReductionWF MixtureGeneralWF FiniteMinmaxWF JoinImageEquivalenceWF ProjectedMonotoneWF; do
  "${LEAN:-lean}" --root="$here" -DwarningAsError=true -o "$out/$f.olean" "$here/$f.lean"
done
