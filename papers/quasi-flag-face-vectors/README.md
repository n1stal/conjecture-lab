# Quasi-flag face vectors need not be flag

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00082](https://aixiv.online/abs/2701.00082)

**Result.** A five-vertex quasi-flag complex has no flag realization of its face vector. The construction gives the sharp least number of vertices in every dimension at least two.

**Original question.** [Constantinescu–Varbaro, Remark 4.4](https://doi.org/10.7146/math.scand.a-15235).

**Prior work and scope.** The manuscript uses the authors’ recursive definition and credits the known flag implication; it does not claim that quasi-flagness is characterized by this construction. The [open-math-results repository](https://github.com/kolinhuang0427/open-math-results/blob/94668e8a8c3be10e0e93a24645263cffa1cb06bf/targets/constantinescu-1004.0170-quasi-flag-fvec/TARGET.md) independently gives the same five-vertex complex, up to relabeling, on the same day, 29 December 2026. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Companion proof · 1 January 2027.** The [argument about the h-vector (1, 5, 7, 1)](https://github.com/n1stal/conjecture-lab/blob/545b5b2bdc050f27397a76d2f6219dec01aa488e/papers/quasi-flag-face-vectors/SCOPE.md) cited in the scope paragraph was missing from this directory. The note explains why this vector cannot be the h-vector of a Cohen–Macaulay flag complex. An independent AI reader checked the argument against [Constantinescu and Varbaro, Theorem 5.3 and Remark 5.5](https://arxiv.org/abs/1004.0170). The paper and its previous editions are unchanged.

**Disclosure.** AI agents developed the paper under Jaime Nistal’s direction. Claude Code updated the prior-work credit, and OpenAI Codex prepared the companion proof for release. No human peer review or formal verification is claimed.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized. On 31 December 2026 Claude Code added the credit to the work above and rebuilt the PDF. The theorem and its proof are unchanged. An independent AI reader then compared the new credits with the cited sources, and we corrected the errors it found. The [previous edition](https://github.com/n1stal/conjecture-lab/tree/952d9f2dd66339675d3fd61f993eb0f433c37b0b/papers/quasi-flag-face-vectors) is kept.

Included reproducibility code: [`check.py`](check.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

The PDF was rebuilt with Tectonic 0.17.0:

```sh
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
```
