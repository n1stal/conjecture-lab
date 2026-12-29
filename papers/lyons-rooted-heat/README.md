# Rooted-copy domination does not control heat traces

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2612.12297](https://aixiv.online/abs/2612.12297)

**Result.** Refutes the finite rooted-copy domination inequality for normalized continuous-time return probability, with an exponential reversal at each fixed positive time. The infinite Cayley question is distinct.

**Original question.** [Lyons, §4 equation (4.1)](https://arxiv.org/pdf/1602.06995#page=9).

**Prior work and scope.** Lyons’s fractional-tiling result remains valid. The nearby generalized hinge example has different hypotheses; the present witnesses are finite connected simple pairs, also with induced rooted copies. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`verify.js`](verify.js). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
