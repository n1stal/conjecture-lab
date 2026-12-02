# Counterexamples to Cardoso's adverse graph conjecture

**Author:** Jaime Nistal. AI-assisted proof development and Lean
formalization with OpenAI Codex/Dot.

The conjecture [Cardoso, Conjecture 4.2](https://arxiv.org/abs/1811.05516v1)
is false. For every even integer q≥6, take the cyclic Latin square graph
on (Z/qZ)², with two distinct vertices adjacent if they have the same
row, column or row-plus-column symbol. Its least adjacency eigenvalue
is −3, its convex quadratic-programming upper bound on the stability
number is q, and its actual independence number is q−1. Both
the eigenvalue and quadratic optimum stay unchanged on deleting
the open neighborhood of any vertex. Thus this is an infinite family
of adverse graphs that are not Q-graphs.

- Full written proof: [PROOF.md](PROOF.md)
- Exact Lean statements: [Challenge.lean](Challenge.lean)
- Formalized proof: [Solution.lean](Solution.lean) and its imported modules.

All solution proofs pass strict Lean with only the standard axioms.
The Challenge file contains only intentional theorem placeholders.
