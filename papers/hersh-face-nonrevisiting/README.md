# Face nonrevisiting from two-dimensional faces

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00033](https://aixiv.online/abs/2701.00033)

**Result.** A directed path in the stated lattice-oriented simple polytopes cannot leave a face and later return. A local two-face condition extends the proof to some nonsimple cases.

**Original question.** [Hersh, face-nonrevisiting conjecture](https://arxiv.org/abs/1802.04342).

**Prior work and scope.** Distinguishes Hersh’s original assumptions from the nonsimple extension and uses the orientation properties proved in her paper. No statement about arbitrary orientations follows. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
