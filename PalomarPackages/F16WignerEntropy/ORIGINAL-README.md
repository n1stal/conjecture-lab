# An explicit mode-independent gap above the purity bound for Wigner entropy

Jaime Nistal (Conjecture Lab; AI-assisted research by OpenAI Codex).

## Exact theorem

The source resolves the minimal explicit-positive-gap target in
Open Quantum Problems F16 (https://openquantumproblems.com/p/F16).
For every positive integer m and every Wigner-positive density operator
on the bosonic Hilbert space L²(R^m), with ℏ=1, its physical
differential Shannon entropy satisfies

    h(W_ρ) > m ln(2π) + 1/4000.

The additive margin is **uniform in m** and needs no energy, covariance,
rank, tail, or Gaussian hypothesis. It does not claim the exact infimum
or its attainment.

The actual endpoint is `F16.uniform_shannon_gap` in
`lean/MasterGap.lean`. Its literal statement is

    ∀ (m : ℕ), 0 < m → ∀ ρ : F16.DensitySpectrum m,
      F16.WignerPositive ρ →
      ENNReal.ofReal ((m : ℝ) * Real.log (2 * Real.pi) + 1/4000) <
        F16.shannon ρ

The density spectrum is a countable family of orthogonal normalized
measurable complex L² eigenwaves and a nonnegative probability sequence
of eigenvalues. The standard trace-class spectral theorem identifies this
model with all density operators on L²(R^m), m≥1; that operator
representation theorem is mathematical background, not a separate Lean
endpoint. Wigner positivity uses the literal unscaled physical Wigner
integral, and entropy is its extended nonnegative integral. The proof
derives physical Fourier and Moyal identities, pure and mixed outer
interference, Weyl/ambiguity symmetry, exact normalization, entropy
rescaling, probability-TV estimates and the indicator Fourier doubling
obstruction. None is assumed as a surrogate Wigner axiom.

The accompanying mathematical paper gives the stronger uniform Shannon
margin 1/960, and the dimension-uniform Rényi margin (2−α)/4000 for
0<α<2. Those stronger mathematical conclusions have passed independent
internal mathematical audit, but are **not** claimed as end-to-end
verified Lean endpoints. No external peer review or absolute priority
claim.

## Replay

The source uses Lean 4.36.0, commit
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, and Mathlib commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. On Linux, with the pinned
dependencies already built, set environment variables LEAN (absolute
pinned executable path) and MATHLIB_LEAN_PATH (colon-separated
dependency-only Lean build directories). Run:

    cd lean
    ./fresh-replay.sh

The script creates an isolated empty object and log directory (or an
explicit empty F16_OUTPUT_ROOT) and runs all 19 ordered source modules
serially, with strict warnings-as-errors and a conservative memory
guard. It does not read any previous project object. The exact receipt
is `fresh-replay-20261204.log`. The final endpoint depends only on
propext, Classical.choice, and Quot.sound. No admitted proof steps or
project object files are included. A few historical source comments
describe early draft status; the fresh receipt and hashes establish
the final verified status.

## Source and prior work

The original Wigner-entropy discussion is Van Herstraeten, Cerf and
Chabaud, arXiv:2609.24670v1; the prior explicit purity floor is
Dias–Prata (Ann. Henri Poincaré 24 (2023) 2341–2362,
arXiv:2303.10531). He, version 1.7, Zenodo 23630636,
doi:10.5281/zenodo.23630636, §9, already proved a positive fixed-mode
gap with a dimension-dependent constant. We do not claim first
fixed-dimension strictness. Prior outer interference is
Van Herstraeten–Cerf (Phys. Rev. A 112, 062207 (2025), arXiv:2411.05562v2).
The shifted-product symmetry draws on Demange (J. London Math. Soc.
72 (2005) 717–730, DOI 10.1112/S0024610705006903), whose result is
credited and rederived for this exact normalization.

- paper/paper.pdf: complete mathematical paper, with formal scope marked.
- paper/paper.tex: typesetting source.
- INDEPENDENT-SEMANTIC-AUDIT-20261204.md: independent internal review.
- verify_constants.py / log: exact rational endgame constants.
- lean/SOURCE-SHA256.txt: exact source manifest.
