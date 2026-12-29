# The sharp unitary bound for five pentagonal minors

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2612.12292](https://aixiv.online/abs/2612.12292)

**Result.** Proves the exact maximum 27/25 and identifies two equality orbits under diagonal phases. It does not settle the six-dimensional or general Marcus–de Oliveira questions.

**Original question.** [Chen, v2 §3.1, unrestricted five-minor maximum](https://hexagonmath.org/2612.05896v2).

**Prior work and scope.** Wu–Peng provide the witness, the sharp circulant result and the equivalent optimal values on contractions and corners. The new certificate treats unrestricted inputs and proves rigidity. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`equality.py`](equality.py), [`verify.py`](verify.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
