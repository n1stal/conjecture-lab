# The exact simplex–diamond dilation scales

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00906](https://aixiv.online/abs/2701.00906)

**Result.** The universal simplex–diamond scale is k for k blocks, and the unequal-scale criterion is that reciprocal scales sum to at most one.

**Original question.** [Passer, question after (2.26)](https://arxiv.org/pdf/1803.09212#page=11).

**Prior work and scope.** Transfers the normalized-trace and mutually unbiased bases method of Designolle–Farkas–Kaniewski and Designolle–Farkas to the signed-diamond setting. The existing lower-bound mechanism is credited. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`verify.py`](verify.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
