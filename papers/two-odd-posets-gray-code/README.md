# Transposition Gray codes for the union of two odd-order posets

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** The linear extensions of a disjoint union of two odd-order posets have a transposition Gray path, and a cyclic code exists precisely when at least one factor is not a chain.

**Original question.** [Savage, §9, two odd-order components](https://doi.org/10.1137/S0036144595295272).

**Prior work and scope.** The proof uses interleavings and Johnson-graph traversal, and extends the two-tree question to arbitrary factors. No solution to the general Ruskey conjecture or priority claim for known series-parallel cases is made. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`verify.js`](verify.js). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
