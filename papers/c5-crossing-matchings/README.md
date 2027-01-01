# The geometric Turán density of five-cycle crossing matchings

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00025](https://aixiv.online/abs/2701.00025)

**Result.** Forbidding a five-cycle crossing matching allows a quadratic edge count; the sharp asymptotic densities are 3/8 times n² in general position and 1/4 times n² in convex position.

**Original question.** [Fulek–Suk, 2011 preprint crossing-matching conjecture](https://arxiv.org/pdf/1004.2850v2#page=3).

**Prior work and scope.** The claim refers to the cited preprint’s conjecture, not a purported journal wording. The convex case is also related to earlier cyclic-chromatic theorems; the paper identifies the scope of each comparison. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`check-analytic.py`](check-analytic.py), [`check-positive.py`](check-positive.py), [`four-class.cpp`](four-class.cpp). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
xelatex -halt-on-error -interaction=nonstopmode paper.tex
```
