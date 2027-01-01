# A syndetic minimal additive complement robust under sparse edits

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00078](https://aixiv.online/abs/2701.00078)

**Result.** Produces a syndetic minimal additive complement robust under edits of symmetric lower asymptotic density zero, with arbitrarily lacunary partners.

**Original question.** [Burcroff–Luntzlara, §6 Question 2](https://arxiv.org/abs/2006.12481).

**Prior work and scope.** The affirmative result concerns the syndetic existence question, not a general classification of minimal complements. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
