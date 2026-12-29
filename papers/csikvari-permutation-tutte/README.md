# The fully leafed complete bipartite graph is not extremal for the permutation Tutte polynomial

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** The fully leafed balanced complete bipartite graph is not extremal for the permutation Tutte axis product. An exact finite counterexample and an infinite family are supplied.

**Original question.** [Csikvári, Conjecture 7.4](https://arxiv.org/abs/2502.19196v2).

**Prior work and scope.** The proof uses Csikvári’s integral representation. This is not a counterexample to Conjecture 7.3 or to the ordinary Merino–Welsh conjecture. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`verify.py`](verify.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
