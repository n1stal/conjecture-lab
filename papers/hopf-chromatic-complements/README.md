# When can a Hopf map take chromatic symmetric functions to graph complements?

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00035](https://aixiv.online/abs/2701.00035)

**Result.** Characterizes characteristic-zero graded Hopf maps sending families of weighted chromatic symmetric functions to their complements. For unweighted and hereditary families the paper also treats unrestricted maps.

**Original question.** [Lin–Pierson, §9](https://arxiv.org/abs/2509.16318).

**Prior work and scope.** Credits the authors’ graded examples and prior coefficient equations. It does not classify unrestricted maps for arbitrary weighted families. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`check.py`](check.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
