# Cape–Zemel Conjectures 6.2 and 6.4

**Proved, in all dimensions, with stronger scope.** The quadratic multiplicity in their generating numerator cannot decrease when two label multiplicities are exchanged so that the greater multiplicity moves to the smaller label. Neither adjacent labels nor the permutation-ascent hypothesis is necessary.

- Original: Noah Cape and Shaul Zemel, [arXiv:2411.08465v1](https://arxiv.org/abs/2411.08465v1), Conjecture 6.2.
- Author: Jaime Nistal; research and machine formalization assisted by OpenAI Codex/Dot.
- [Full written proof](PROOF.md)
- `Challenge.lean`: independent exact source statements and definitions.
- `Solution.lean`: unconditional proof of the source theorem and reduced-word independence.
- Build with the pinned Lean/Mathlib toolchain: `lake build`.

This proves Conjecture 6.2, not the stronger separately stated Conjecture 6.1. The proof uses finite-dimensional harmonic subset spaces, canonical bracket matchings, and exact Demazure recurrences, with no external standard-monomial assumptions. Mechanical verification does not imply human peer review.

**Cubic counterexample:** Conjecture 6.4 is false even for strict heights: permutation `465231`, heights `(1,4,5)`, content `(1,1,2,2,2,2)`. The cubic coefficient is 1 but the content is outside the proposed support set. See `CapeCubic.lean` and the final section of PROOF.md.
