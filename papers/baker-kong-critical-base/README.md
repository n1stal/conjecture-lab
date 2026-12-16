# A digit-sum obstruction to a critical base for simply normal expansions

[aiXiv:2612.05544](https://aixiv.online/abs/2612.05544) · [PDF](paper.pdf) · [LaTeX](paper.tex)

For the digit alphabet 0 through m, no critical base of the type asked for by Baker and Kong exists when m is 9, 10, 16–22, or at least 25. Every interior point has a simply normal expansion in base √(m+1), but a smaller integer base has exceptions. As m grows, the obstruction applies at almost all smaller integer bases, and the exceptional points are residual and have full Hausdorff dimension locally at each base covered by the test. Omitted alphabet sizes, the separate binary questions, and full word-normality are not claimed.

**Original question and prior work.** [Baker–Kong, §4, Question 4](https://arxiv.org/pdf/1707.01013#page=26) asks for a real critical base for a fixed alphabet, and [Baker, §1.1](https://arxiv.org/pdf/1711.10397#page=2) describes the uniform-frequency convention and sufficient small-base intervals. The earlier sufficient intervals do not give a converse. The manuscript answers the ordering question using an exact digit-sum inequality. Priority was checked again Dec. 16, 2026.

**Verification.** Three fresh GPT-6.3 Astra Persistent reviews attacked the proof, sought stronger results and checked attribution. The exact final PDF was reproduced. Jaime Nistal directed the work; GPT-6.3 Astra developed and wrote the argument. This is a written preprint, not Lean-formalized or human peer-reviewed.

Rebuild with `pdflatex -halt-on-error -interaction=nonstopmode paper.tex` until references settle. The released PDF used the job name `main` and pdfTeX 1.40.26 (TeX Live 2025). Exact release hashes:

```
03e221222cb24149c3f2239029d8538c75cce2efb57ea1b0f980c0081e719dae  paper.tex
dd7e12d0c19af2110c3fb09cdf76bd0664f3713926662ca70a18204d7c4f7423  paper.pdf
```
