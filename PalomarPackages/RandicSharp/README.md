# Sharp Randić matching bound

Resolves the stronger source assertions of Akbari et al. (arXiv:2402.12884v3, Section 5): every finite simple graph satisfies both the exact near-perfect lower bound extended to all graphs and the optimal universal coefficient 1 in the matching-number power bound. The complete asymptotic optimal ratio is proved to converge to 3·2^(-1/3), using a new uniform lower estimate and the source generalized-windmill construction.

The weaker existence of a positive constant was previously proved by @vjdad4m (Ponti), Left to Solve PR #37560. We explicitly credit that prior work; this package proves the stronger bounds.

- Written proof: PROOF.md.
- Fully checked Lean modules: all 13 proof modules (see lakefile.toml and PROOF.md).
- Standalone canonical challenge: Challenge.lean.
- Lean 4.36.0 and pinned Mathlib, build via lake build Solution.
