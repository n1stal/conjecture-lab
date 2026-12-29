# Ellipsoids refute Błocki’s complex isoperimetric conjecture

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2612.12296](https://aixiv.online/abs/2612.12296)

**Result.** Refutes the inequality for the integral of the unpowered Levi curvature on complex ellipsoids. It also specifies the full positive range of the normalized ratio among fixed-volume real ellipsoids in complex dimension at least two.

**Original question.** [Błocki’s total boundary Levi-curvature isoperimetric question](https://doi.org/10.1007/s13373-014-0058-2).

**Prior work and scope.** The manuscript distinguishes Błocki’s already-known counterexample to the powered inequality and credits the earlier formulation of the unpowered problem. No claim concerns the ball Talenti question. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`check_ellipsoids.py`](check_ellipsoids.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
