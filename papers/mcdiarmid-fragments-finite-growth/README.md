# Large fragments at prescribed growth in unlabelled bridge-alterable graph classes

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** At any prescribed finite exponential growth rate greater than one, the expected fragment size can reach n/h(n) infinitely often for any h tending to infinity.

**Original question.** [McDiarmid, unlabelled bridge-alterable graph classes](https://arxiv.org/abs/2001.05256).

**Prior work and scope.** Kang already refuted the base fragment conjecture with superexponential growth (10.5281/zenodo.24453890). The new strengthening fixes the exponential growth rate and does not resolve a connectivity claim. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`verify.js`](verify.js). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
