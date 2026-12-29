# A counterexample to the Cameron–Mol edge-addition conjecture

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** The 22-vertex antiprism has no edge addition that increases mean subtree order. The exact certificate checks every nonedge and also confirms every deletion lowers the mean.

**Original question.** [Cameron–Mol, Conjecture 1.2](https://doi.org/10.1002/jgt.22621).

**Prior work and scope.** Cambie–Jooken–Wagner restate the conjecture and obtain small improving orbits; Schubr treats complete bipartite graphs and small orders. This does not refute the tree-only case or the distinct edge-deletion question. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`compare.py`](compare.py), [`matrix_check.cpp`](matrix_check.cpp), [`verify.py`](verify.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
