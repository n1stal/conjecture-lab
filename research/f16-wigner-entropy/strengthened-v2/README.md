# An explicit mode-independent gap above the purity bound for Wigner entropy

Jaime Nistal (Conjecture Lab; AI-assisted research by OpenAI Codex).

## Exact theorem

The source resolves the minimal explicit-positive-gap target in
Open Quantum Problems F16 (https://openquantumproblems.com/p/F16).
For every positive integer m and every Wigner-positive density operator
on the bosonic Hilbert space L²(R^m), with ℏ=1,

    h(W_ρ) > m ln(2π) + 1/960

and for every real exponent 0 < α < 2,

    h_α(W_ρ) > m ln(2π) + (2−α)/4000.

The additive positive margins are uniform in m, with no energy,
covariance, rank, tail, or Gaussian hypothesis. The results do not
determine the exact infimum or its attainment.

Both exact statements are now strict Lean theorems, in the combined
endpoint F16.uniform_entropy_gaps : F16.ShannonTarget ∧ F16.RenyiTarget
(lean/StrongSolution.lean), using the literal definitions in
lean/PhysicalModel.lean. The individual endpoints are
F16.uniform_shannon_gap_960 and F16.uniform_renyi_gap.
The earlier 1/4000 Shannon endpoint remains byte-for-byte intact.

DensitySpectrum is a countable orthogonal family of normalized
measurable complex L² eigenwaves and a sequence of nonnegative weights
with sum 1. This represents every density operator on this (infinite
dimensional separable) Hilbert space by the usual trace-class spectral
theorem, with measurable representatives. WignerPositive refers to
the actual physical Wigner integral with π^−m prefactor, not a proxy.
The Shannon entropy is literally its nonnegative extended
Lebesgue integral. For α≠1 the Rényi target uses the corresponding
strict *exponentiated moment* inequality, with opposite comparison
direction above α=1. No infinite moment is totalized to a finite log.
The α=1 branch is the matching weaker margin 1/4000, implied by
the separate stronger Shannon theorem. All normalization, Moyal,
Fourier symmetry, interference, convolution continuity, quantitative
KL/Hellinger rounding and averaging bridges are proved.

## Verification

Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Set LEAN to the pinned lean executable and
MATHLIB_LEAN_PATH to the public pinned dependency-only object paths,
or use the script in the original pinned workspace (default paths).
Then:

    cd lean
    ./fresh-replay.sh

This performs an isolated empty-output serial build of every ordered
source module with strict warnings-as-errors and a conservative
memory guard. It does not load earlier project objects. The exact
fresh replay receipt and per-module source hashes accompany the source.
Both individual strong endpoints and the combined theorem print the
standard axioms only: propext, Classical.choice, Quot.sound.
No admitted proof steps or compiled project objects are included.
The original 19 modules are byte-identical with the previously
sealed proof. Eleven additional modules close the stronger bounds.

## Source and prior work

The original Wigner-entropy discussion is Van Herstraeten, Cerf and
Chabaud, arXiv:2609.24670v1. The prior purity floor is Dias–Prata
(Ann. Henri Poincaré 24 (2023) 2341–2362, arXiv:2303.10531).
He, version 1.7, Zenodo 23630636, doi:10.5281/zenodo.23630636, §9,
already proved an earlier positive fixed-mode gap with a mode-dependent
constant. We do not claim first fixed-dimension strictness. Prior outer
interference is Van Herstraeten–Cerf (Phys. Rev. A 112, 062207 (2025),
arXiv:2411.05562v2). The shifted-product Fourier symmetry draws on
Demange (J. London Math. Soc. 72 (2005) 717–730,
DOI 10.1112/S0024610705006903), rederived for the exact physical model.

- paper/paper.pdf and .tex: complete mathematical proof, all formal
  scopes correctly marked, no sharper optimum claim.
- INDEPENDENT-STRONG-SEMANTIC-AUDIT-20261204.md: independent source review.
- INDEPENDENT-MATHEMATICAL-AUDIT.md: independent conceptual audit.
- fresh-strengthened-20261204.log: strict fresh source-only receipt.
- lean/SOURCE-SHA256.txt: exact source manifest.

Independent AI-assisted mathematical and source auditing, not human
peer review or source-author endorsement. No publication claimed here.
