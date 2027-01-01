# Large fragments at prescribed growth in unlabelled bridge-alterable graph classes

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00037](https://aixiv.online/abs/2701.00037)

**Result.** At any prescribed finite exponential growth rate greater than one, the expected fragment size can reach n/h(n) infinitely often for any h tending to infinity.

**Original question.** [McDiarmid, unlabelled bridge-alterable graph classes](https://arxiv.org/abs/2001.05256).

**Prior work and scope.** Kang already refuted the base fragment conjecture with superexponential growth (10.5281/zenodo.24453890). The new strengthening fixes the exponential growth rate and does not resolve a connectivity claim. A. Vázquez Velasco had already written [another counterexample](https://doi.org/10.5281/zenodo.25792506) to both fragment conjectures, Conjectures 3 and 4, in note S0234. The archive, released on 30 December 2026, records its text from 19 December. Our first edition missed it. It does not prescribe the growth rate. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized. On 31 December 2026 Claude Code added the credit to the work above and rebuilt the PDF. The theorem and its proof are unchanged. An independent AI reader then compared the new credits with the cited sources, and we corrected the errors it found. The [previous edition](https://github.com/n1stal/conjecture-lab/tree/952d9f2dd66339675d3fd61f993eb0f433c37b0b/papers/mcdiarmid-fragments-finite-growth) is kept.

Included reproducibility code: [`verify.js`](verify.js). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

The PDF was rebuilt with Tectonic 0.17.0:

```sh
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
```
