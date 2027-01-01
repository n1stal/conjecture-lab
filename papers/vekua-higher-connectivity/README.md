# Vekua domains in every higher connectivity

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00072](https://aixiv.online/abs/2701.00072)

**Result.** For every n ≥ 5, we construct a bounded planar domain with n analytic boundary curves. A nonconstant harmonic function has constant value and constant nonzero outward normal derivative along each curve. The constants can vary from one curve to another.

**Original question.** [Khavinson, Solynin and Vassilev, §5](https://doi.org/10.1007/BF03321084) discuss the harmonic boundary problem. The [original article](https://www.unm.edu/~vassilev/quadr.pdf#page=12) and the [AIM 702 statement](https://github.com/MColbrook/AIM/blob/b2ec0fac559f532fc0ed04fce81deea0ce07c68b/problems/702-vekua-s-harmonic-boundary-problem-in-connectivity-at-least-three.md) give the precise hypotheses.

**Prior work and scope.** [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P008724/v/1/) constructed a four-boundary example and left higher connectivities open. We extend his reflection method by arranging the satellite holes in a regular polygon. The maximum principle excludes a single boundary curve, an annulus realizes two, and [Matthew Colbrook](https://github.com/MColbrook/AIM/blob/b2ec0fac559f532fc0ed04fce81deea0ce07c68b/research/solutions/702-vekua-s-harmonic-boundary-problem-in-connectivity-at/main.pdf) ruled out three. The possible counts are therefore 2 and every n ≥ 4. We make no claim to classify the shapes or to have first refuted the conjecture.

**Access note · 1 January 2027.** The Zenodo record cited in the bibliography has been removed. [He’s original paper (PDF)](https://worldresearchstate.com/research/papers/WRS-P008724/v/1/paper.pdf) remains available in the author’s archive. The [version record](https://worldresearchstate.com/research/papers/WRS-P008724/v/1/record.json) gives the file checksum and the publication date of 13 December 2026.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`check_balance.py`](check_balance.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
