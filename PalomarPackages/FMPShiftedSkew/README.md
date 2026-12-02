# Arbitrary shifted skew order polynomials are coefficientwise nonnegative

Complete Lean formalization of **Ferroni–Morales–Panova, Conjecture 7.10** (also Conjecture 1.5(3)), from [Skew shapes, Ehrhart positivity, and beyond](https://arxiv.org/html/2503.16403v3#S7.SS3).

**Scope:** every shifted-skew diagram and every coefficient, including empty rows, disconnected diagrams, and the empty diagram. The exact factorial-scaled nonnegative-integrality assertion and existence of the counting polynomial are verified. The earlier straight-shape proof of Marberg–Morales–Yu (arXiv:2611.19371, Theorem 6.16) is credited. No other conjecture in FMP's paper is claimed here.

- [Full written proof](PROOF.md)
- [Literal problem statement](Challenge.lean)
- [Verified endpoints](Solution.lean)
- [Formalization metadata](formalization.yaml)

The supporting modules give exact lattice-path, determinant, exterior-algebra, triangular-inverse, beta-integral and ideal/filter derivations; no numerical fit, finite cutoff or external conjectural input is used. Lean 4.36.0 with pinned Mathlib. Run `lake build Solution`.
