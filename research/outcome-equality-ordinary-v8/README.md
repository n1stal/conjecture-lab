# Ordinary and projected equality facets at the sharp setting excess

Exact Lean endpoint: `OrdinaryExcess.ordinary_excess_three_facets`
in `lean/OrdinaryExcessSolution.lean`. For every n≥0, common alphabet
size k=12+n, Alice k+3 and Bob k+64 settings. The actual projected
local (raw equality table) and ordinary local (all outcome
probabilities) convex hulls have affine dimensions (k+3)(k+64) and
d=(1+(k+3)(k−1))(1+(k+64)(k−1))−1, respectively. The same valid
functional exposes a face of dimension one less in both. Local optimum
k−1 and exactly k for a normalized finite-dimensional strategy,
nonsignalling and unrestricted normalized-probability models. A real
maximally entangled ququart and grouped projective measurements suffice.

Together with the already strict two-excess companion obstruction
(min(|X|,|Y|)≤k+2), this proves the exact optimal smaller-setting
excess three for every k≥12 for both projected and ordinary proper raw
equality facets. The original Faleiro et al. strict upper-gap conjecture
is already disproved by the earlier fixed source. This grouped
strengthening does not resolve Gill's lower-gap conjecture, ordinary
ternary facetness, or the sharp excess for k<12.

The source uses the independently replayed sharp projected construction
as its twelve-letter seed. Exact ordinary normal elimination by global
label swaps reduces to three canonical rank systems (3511 exact integer
rows). All three determinants and all selected words are checked in the
Lean kernel, with no numerical rank trust. The earlier analytic
ordinary-facet apex lift then applies at every larger alphabet.

Sources: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Run the independent certificates:
    python -B verify_canonical.py
    python -B exact_projectors.py --verify
To regenerate the same literal rank data source (use a copy):
    python -B lean_data_ordinary.py
    python -B refine_anchors.py
    python -B refine_blockers.py
Then check all source hashes against lean/SOURCE-SHA256SUMS.

For fresh strict Lean replay with pinned dependencies:
    cd lean
    LEAN=/path/to/lean MATHLIB_PATH=/path/to/mathlib-and-dependency-oleans ./replay.sh

The exact source-only package includes all 81 local Lean modules,
complete analytic proof notes, independent audits, and exact certificate
data. No compiled objects are required. See VERIFICATION.md for the
terminal check status. Preserve prior mathematical attribution and
AI-assistance disclosure in the grouped manuscript.
