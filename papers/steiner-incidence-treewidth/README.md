# Treewidth and positive semidefinite forcing of Steiner triple incidence graphs

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** Every nontrivial Steiner triple incidence graph on v points has positive semidefinite zero-forcing number and treewidth exactly v−2.

**Original question.** [Deaett–Hall, Question 5.1](https://arxiv.org/pdf/1708.07741#page=11).

**Prior work and scope.** Improves the formerly established small instances to every system. This does not compute the positive semidefinite minimum rank. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`verify.js`](verify.js). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
