# The first truncated eigenvalue is determined by the circumradius

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2612.12290](https://aixiv.online/abs/2612.12290)

**Result.** Proves the generalized positive-LSC principal eigenvalue formula for minus the largest Hessian eigenvalue on bounded convex domains. The fixed-perimeter and fixed-diameter claims follow; this is not about the ordinary Laplacian.

**Original question.** [Parini–Rossi–Salort, §4, Conjectures 4.1–4.3](https://doi.org/10.5565/publmat6622201).

**Prior work and scope.** Credits the published conjectures and Jung’s enclosing-ball theorem. The new directional comparison gives the exact eigenvalue in every ambient dimension. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
