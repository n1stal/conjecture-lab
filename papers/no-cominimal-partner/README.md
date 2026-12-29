# A set of integers with both kinds of minimal additive complement and no co-minimal partner

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** An eventually periodic set is a minimal additive complement to some set and has a minimal complement, yet has no co-minimal partner.

**Original question.** [Burcroff–Luntzlara, §6 Question 3](https://arxiv.org/abs/2006.12481).

**Prior work and scope.** The existence portions use mechanisms already captured by Kiss–Sándor–Yang. The separation is the nonexistence of a co-minimal partner. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
