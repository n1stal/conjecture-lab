# Intervals locally maximize Fourier moments at every real exponent above two

[aiXiv:2612.05545](https://aixiv.online/abs/2612.05545) · [PDF](paper.pdf) · [LaTeX](paper.tex)

For each fixed real p>2, intervals are strict local maximizers (modulo affine equivalence) of the normalized Fourier L^p moment of a real indicator on the line. The paper gives the sharp deficit orders below, at and above p=3. It does not claim optimal constants, global maximality, a result in higher dimensions, or a complex-majorant theorem.

**Original question and prior work.** [Christ v2, §§2.3 and 2.7](https://arxiv.org/pdf/1506.00153v2#page=5) and [Christ’s MSRI slide 49 reporting numerical work with Wilkening](https://legacy.slmath.org/workshops/803/schedules/21811/documents/3001/assets/27992#page=49) give the one-dimensional local question and partial cases. The paper credits prior near-even global and large-exponent local estimates, the first-variation results and the announced result at p=3. [Maldague’s quantitative work](https://arxiv.org/abs/1802.01748) treats majorized functions near even exponents, a different scope. The final public priority recheck was Dec. 16, 2026.

**Verification.** Three fresh GPT-6.3 Astra Persistent reviews attacked the proof, sought improvements and checked attribution and scope. The exact final PDF was reproduced. Jaime Nistal directed the work; GPT-6.3 Astra developed and wrote the argument. This is a written preprint, not Lean-formalized or human peer-reviewed.

Rebuild with `pdflatex -halt-on-error -interaction=nonstopmode paper.tex` until references settle. The released PDF used the job name `main` and pdfTeX 1.40.26 (TeX Live 2025). Exact release hashes:

```
49c8678d5a2e844364622ab553d6f0c8f1cda056aba3b8c825086c4fc2c798ad  paper.tex
a6096d9d9c5b2ace21b45dc84c70e7891124da4306957f8e9937052b78de37f9  paper.pdf
```
