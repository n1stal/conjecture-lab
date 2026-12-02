# Cardoso Q-graph recognition

A precise Lean-verified reduction from linear cubic 3D matching to recognition of Q-graphs with degree 6 and least adjacency eigenvalue −3. The accompanying proof derives NP-completeness using the cited prior matching-hardness theorem (complexity metatheorem not formalized).

- Source: Cardoso, arXiv:1811.05516, §4.
- Prior hardness: Döcker et al., arXiv:2611.31145, Corollary 8.4.
- `Challenge.lean`: standalone exact theorem statement.
- `Solution.lean`: full proof, no sorry; standard axioms.
- `PROOF.md`: mathematical proof and exact complexity scope.

Lean 4.36.0, pinned Mathlib. Run `lake build Solution`.
