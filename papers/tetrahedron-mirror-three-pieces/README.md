# Two pieces do not suffice to mirror almost every tetrahedron

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** Almost every tetrahedron needs at least three finite polyhedral pieces to reassemble under direct isometries into its mirror, even allowing disconnected pieces. The exact worst case is not settled.

**Original question.** [Forgotten Open Questions from Classical Works, §6 item 2](https://hexagonmath.org/pdf/2612.07480v1#page=14).

**Prior work and scope.** Credits Jessen’s six-piece construction and distinguishes planar dissection results. The obstruction uses the signed affine-plane measure and generic tangent cones. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`check_fixtures.py`](check_fixtures.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
xelatex -halt-on-error -interaction=nonstopmode paper.tex
```
