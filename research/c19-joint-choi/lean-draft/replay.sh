#!/usr/bin/env bash
# Source-only strict replay in an empty output directory.
# Requires pinned Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
# Set LEAN and MATHLIB_LEAN_PATH explicitly outside the original workspace.
set -eo pipefail
cd "$(dirname "$0")"
export OUT="${OUT:-$PWD/fresh}"
if [[ -e "$OUT" ]] && [[ -n "$(ls -A "$OUT")" ]]; then
  echo "Refusing nonempty replay directory: $OUT" >&2
  exit 2
fi
mkdir -p "$OUT"
OUT="$(realpath "$OUT")"
export OUT
mods=(PhysicalPauli PhysicalJoint ActualAmplification ScalarRoot LagrangeWeights PartialFractions RadixCode GaussianModel GaussianCoords FactorizedSpectra GeometricFull BornInvariant GaussianRows GeometricFlip RowBorn SignedMixture PairKernel GapRowLaw RatioGrouping PermutedSpectrum BlochCoordinates BlochLaw Solution)
printf '%s\n' "${mods[@]}" > "$OUT/modules.txt"
sha256sum "${mods[@]/%/.lean}" > "$OUT/SOURCES.sha256"
for mod in "${mods[@]}"; do
  ./check-one.sh "$mod"
done
echo "STRICT SOURCE-ONLY PASS: ${#mods[@]}/${#mods[@]} modules"
