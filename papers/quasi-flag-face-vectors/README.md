# Quasi-flag face vectors need not be flag

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** A five-vertex quasi-flag complex has no flag realization of its face vector. The construction gives the sharp least number of vertices in every dimension at least two.

**Original question.** [Constantinescu–Varbaro, Remark 4.4](https://doi.org/10.7146/math.scand.a-15235).

**Prior work and scope.** The manuscript uses the authors’ recursive definition and credits the known flag implication; it does not claim that quasi-flagness is characterized by this construction. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`check.py`](check.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
