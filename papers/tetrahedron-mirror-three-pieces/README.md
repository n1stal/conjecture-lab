# Two pieces do not suffice to mirror almost every tetrahedron

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** Almost every tetrahedron needs at least three finite polyhedral pieces to reassemble under direct isometries into its mirror, even allowing disconnected pieces. The exact worst case is not settled.

**Original question.** [Forgotten Open Questions from Classical Works, §6 item 2](https://hexagonmath.org/pdf/2612.07480v1#page=14).

**Prior work and scope.** Credits Jessen’s six-piece construction and distinguishes planar dissection results. The obstruction uses the signed affine-plane measure and generic tangent cones. One day after our first edition, [Russell](https://doi.org/10.5281/zenodo.25807494) independently proved the same bound for generic tetrahedra, with an explicit example, and showed that for every large n some n-simplex needs at least c(n+1)^(1/6) pieces. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized. On 31 December 2026 Claude Code added the credit to the work above and rebuilt the PDF. The theorem and its proof are unchanged. An independent AI reader then compared the new credits with the cited sources, and we corrected the errors it found. The [previous edition](https://github.com/n1stal/conjecture-lab/tree/952d9f2dd66339675d3fd61f993eb0f433c37b0b/papers/tetrahedron-mirror-three-pieces) is kept.

Included reproducibility code: [`check_fixtures.py`](check_fixtures.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

The PDF was rebuilt with Tectonic 0.17.0:

```sh
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
```
