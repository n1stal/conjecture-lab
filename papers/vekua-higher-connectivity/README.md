# Vekua domains in every higher connectivity

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** Constructs every connectivity n≥5; together with the prior annulus and four-boundary cases and the three-boundary obstruction, the possible counts are 2 and n≥4.

**Original question.** [Khavinson–Solynin–Vassilev §5, Vekua’s boundary problem](https://doi.org/10.1007/BF03321084).

**Prior work and scope.** [Zixuan He’s December 13 work](https://worldresearchstate.com/research/papers/WRS-P008724/v/1/) already supplied n=4 and the reflection approach used here; that work explicitly leaves all higher connectivities open. The n≥5 construction extends the approach with a rotating family of satellites. The separate n=3 obstruction is credited to Colbrook. No first-refutation claim. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`check_balance.py`](check_balance.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
