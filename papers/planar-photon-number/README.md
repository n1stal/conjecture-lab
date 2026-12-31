# The circle minimizes the planar Euclidean photon-number integral

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2612.13755](https://aixiv.online/abs/2612.13755)

**Result.** Proves the circle uniquely minimizes the Euclidean planar photon-number integral over smooth regular Jordan curves. The sharp value is 2π².

**Original question.** [Ruijsenaars–Stodolsky, Euclidean planar photon number](https://doi.org/10.1063/1.2836411).

**Prior work and scope.** The Takhtajan–Teo kernel expansion is prior work. The new connection identifies the photon-number excess as the norm of the mixed Grunsky kernel. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Terminology and reference.** In the paper, “positive sum” means a sum of nonnegative terms. It is zero on circles and strictly positive on every other smooth regular Jordan curve in the theorem. The kernel identity is in [Takhtajan and Teo, Part II, Lemma 3.5 and its proof, p. 15](https://arxiv.org/pdf/math/0406408#page=15). The proof expands the trace in an orthonormal basis and equates the weighted coefficient sum with the squared kernel integral. The factor of π depends on the normalization of the kernel.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`check_quadratic.py`](check_quadratic.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
