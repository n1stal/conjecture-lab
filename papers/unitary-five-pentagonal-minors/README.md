# The sharp unitary bound for five pentagonal minors

**Revision · 1 January 2027.** The source ZIP for the [first edition](https://aixiv.online/abs/2612.12292v1) and the [pinned proof directory](https://github.com/n1stal/conjecture-lab/tree/a3ed5004677daefd95f9b8d913c7755779d1ee68/papers/unitary-five-pentagonal-minors) contain the full certificate and the two verification programs. This revision makes the links explicit in the paper and adds the equality checker’s digest to Table 1. The proof, code and certificate are unchanged.

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2612.12292](https://aixiv.online/abs/2612.12292)

**Result.** Proves the exact maximum 27/25 and identifies two equality orbits under diagonal phases. It does not settle the six-dimensional or general Marcus–de Oliveira questions.

**Original question.** [Chen, v2 §3.1, unrestricted five-minor maximum](https://hexagonmath.org/2612.05896v2).

**Prior work and scope.** Wu–Peng provide the witness, the sharp circulant result and the equivalent optimal values on contractions and corners. The new certificate treats unrestricted inputs and proves rigidity. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`equality.py`](equality.py), [`verify.py`](verify.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Run the exact checks with Python 3 and the standard library. The first command checks 339 orbit coefficients, 58 positive semidefinite blocks and 301 dominance rows. The second checks the witness, ranks and phase conditions.

```sh
python3 -B verify.py certificate.json.gz
python3 -B equality.py certificate.json.gz
```

Rebuild the manuscript in this directory twice.

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
