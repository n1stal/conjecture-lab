# Crossings are unavoidable in order-type graphs

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00028](https://aixiv.online/abs/2701.00028)

**Result.** An explicit 11-point integral configuration admits no crossing-free order-type graph. Separated copies give a linear crossing lower bound.

**Original question.** [Bereg–Haghpanah, crossing-free order-type question](https://arxiv.org/pdf/2011.14282#page=11).

**Prior work and scope.** The manuscript credits the original order-type graph definitions and builds a finite obstruction to the exact crossing-free question; it does not assert 11 is the smallest possible order. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`figure.py`](figure.py), [`verify.py`](verify.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

The bundled vector figure is compressed to distinguish it from the standalone manuscript in the catalogue. Recover it as shown below.

Rebuild the manuscript in this directory (run twice):

```sh
xelatex -halt-on-error -interaction=nonstopmode paper.tex
```
