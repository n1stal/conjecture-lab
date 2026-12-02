# The genus hierarchy of matroid Tutte polynomials: strict separation and sublinear reconstruction

This package resolves two original open questions in Miezaki–Oura–Sakuma–Shinohara, *The Tutte polynomials of genus g*, arXiv:2402.06845v1 (2024), §5.3:

- **Conjecture 5.12 (affirmative):** for every positive integer g, there are pairs of arbitrarily large actual finite matroids with identical genus-g Tutte polynomials and distinct genus-(g+1) polynomials. The explicit parity-pattern sparse-paving construction gives consecutive-genus separation for the full hierarchy. This also answers the source's optimal linear-genus separation question (Problem 5.11) by its hierarchy specialization.
- **Problem 5.8 (affirmative, quantitative):** every finite matroid M with b bases can be reconstructed up to actual matroid isomorphism from a genus-g Tutte polynomial with
  g ≤ 4 (floor(sqrt(b)) + 1) (floor(log2(b + 1)) + 5).
  Thus the uniform sufficient genus is O(sqrt(b) log b) = o(b), improving the source's general bound b. More precisely, g = m + 4 + floor(log2(m!)) suffices, where m is the smaller number of parallel classes after omitting loops and coloops in M or its dual.

The exact source polynomial uses integer multivariate indeterminates for all input subsets and unordered pairwise intersections/unions, with rank-deficiency and nullity exponents as in Definitions 1.3–1.4. The selected declarations use real Mathlib Matroid objects, literal MvPolynomial over integers, actual subset ranks and actual mapEquiv isomorphism. No abstract source hypothesis or external mathematical axiom is used.

## Proofs
- [Consecutive-genus separation](SEPARATION-PROOF.md): parity-pattern hyperplane families, finite Boolean test obstruction, exact profile-count comparison, sparse-paving construction.
- [Sublinear reconstruction](RECONSTRUCTION-PROOF.md): exact profile information, deterministic core-class anchors and rank-query constraints, signed marginal support, actual rank-preserving relabeling, basis-count bound and uniform asymptotic estimate.
- [Source and priority audit](SOURCE_AUDIT.md).
- [Verification receipt](VERIFICATION.txt).

## Formal declarations
- `GenusTutteStep.miezaki_conjecture_5_12`
- `GenusTutteStep.reconstruction_genus_bound`
- `GenusTutteStep.miezaki_reconstruction_quantitative`
- `GenusTutteStep.miezaki_problem_5_8`

Lean 4.36.0 and the pinned Mathlib revision in lakefile.toml. Solution source contains no placeholder proofs and uses only standard axioms. Challenge.lean is a standalone source model with four deliberate theorem placeholders for comparison, not part of the solution build. The earlier immutable separation-only v1 package is retained separately.
