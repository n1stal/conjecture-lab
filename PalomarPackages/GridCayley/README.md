# Exact square-grid abelian Cayley hosts

The full previously open range of Fokam Souop–Bitjoka, [Problem 6](https://arxiv.org/html/2611.38607v1#S9), is proved: the minimum abelian Cayley host of a square grid with r×r vertices has exactly r(r+2) vertices for every r≥5. The author's already-proved r=3,4 cases give the full all-r answer. See [PROOF.md](PROOF.md).

The proof is over arbitrary finite abelian groups; it includes the optimal explicit cyclic host and does not assume embeddings are affine. The degree-four case proves affineness and a halo count. Only one finite residual case remains, and it is exhausted by 16 fully kernel-checked searches.

- Selected declaration: `GridCayley.square_grid_minimum`.
- Build: `lake build Solution` (pinned Lean/Mathlib).
- Verify: `#print axioms GridCayley.square_grid_minimum` reports only propext, Classical.choice, Quot.sound.
- Challenge is the independent exact target; its sole intentional sorry is not in the Solution dependency tree.

Jaime Nistal, with OpenAI Codex (AI research/formalization). No independent human peer review or author endorsement claimed.
