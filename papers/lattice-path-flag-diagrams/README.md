# Recognizing lattice-path flag diagrams

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** Characterizes the lattice-point sets that are flag diagrams and proves that every complete monotone path in a flag diagram gives a flag, for arbitrary rank jumps.

**Original question.** [Benedetti–Knauer, Problem 44(a,b)](https://doi.org/10.1007/s00493-024-00085-4).

**Prior work and scope.** Credits the tennis-ball special case, Benedetti–Knauer’s flag-matroid structure and the relevant Bruhat interval/positroid projection result. An integral alcoved-polytope description follows. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`check-alcoved.js`](check-alcoved.js), [`check.js`](check.js). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
