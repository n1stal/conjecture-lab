# Transposition Gray codes for the union of two odd-order posets

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** The linear extensions of a disjoint union of two odd-order posets have a transposition Gray path, and a cyclic code exists precisely when at least one factor is not a chain.

**Original question.** [Savage, §9, two odd-order components](https://doi.org/10.1137/S0036144595295272).

**Prior work and scope.** The proof uses interleavings and Johnson-graph traversal, and extends the two-tree question to arbitrary factors. No solution to the general Ruskey conjecture or priority claim for known series-parallel cases is made. [Vine, 23 December 2026](https://doi.org/10.5281/zenodo.25579813) proves a stronger statement for large posets with equally many even and odd linear extensions and many incomparable consecutive pairs in each, including those of large width. It uses adjacent exchanges only. A criterion of [Vázquez Velasco](https://doi.org/10.5281/zenodo.25792506) also gives such cycles under a condition on every linear extension. The theorem here has no lower bound on size or width. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized. On 31 December 2026 Claude Code added the credit to the work above and rebuilt the PDF. The theorem and its proof are unchanged. An independent AI reader then compared the new credits with the cited sources, and we corrected the errors it found. The [previous edition](https://github.com/n1stal/conjecture-lab/tree/952d9f2dd66339675d3fd61f993eb0f433c37b0b/papers/two-odd-posets-gray-code) is kept.

Included reproducibility code: [`verify.js`](verify.js). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

The PDF was rebuilt with Tectonic 0.17.0:

```sh
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
```
