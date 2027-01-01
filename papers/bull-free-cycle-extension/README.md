# Hamiltonian bull-free chordal graphs are fully cycle extendable

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00022](https://aixiv.online/abs/2701.00022)

**Result.** Every Hamiltonian bull-free chordal graph is fully cycle extendable.

**Original question.** [Lafond–Seamone–Sherkati, Question 2.9](https://arxiv.org/abs/2007.07464v4).

**Prior work and scope.** The modular reduction uses Olariu’s structure and credits the interval-graph case. The thickened-forest path-cover argument gives the new general extension. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`atlas-verifier.py`](atlas-verifier.py), [`graph6-detached-check.cpp`](graph6-detached-check.cpp). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
