# The maximizing supporting hyperplane for a regular simplex and its reflection

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00017](https://aixiv.online/abs/2701.00017)

**Result.** Classifies, in every dimension, the supporting hyperplanes that maximize the volume of the convex hull of a regular simplex and its mirror. The optimal normal is unique up to vertex permutation, with the sign-count rule and exact ratio given in the theorem. Horváth’s original question uses the hull with the orthogonal projection; its maximal ratio is half the corresponding reflected-hull ratio.

**Original question and prior work.** [Horváth, Journal of Geometry 110 (2019), Article 17, Problem 1](https://doi.org/10.1007/s00022-019-0472-4). Horváth already resolved dimensions through five in the corrected 2019 article. The supporting-hyperplane classification in every dimension six and higher is new relative to that work. This concerns supporting hyperplanes, not arbitrary intersecting or disjoint congruent pairs. A scoped prior-work recheck on 29 December 2026 found no directly overlapping earlier result; this is not an absolute priority claim.

**Review and reproducibility.** Independent AI review checked the barycentric-normal reduction, fixed-sign eigenvalue step and adjacent exact radical comparisons. The PDF and TeX use the final R3 proof. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Optional controls require NumPy and SciPy. They check 216 exact ratios using independent facet determinants, 159,674 exact adjacent comparisons, 108 rejected wrong-sign controls and 24,998 disagreements with an incorrect floor formula.

```sh
python3 check.py
```

Build the manuscript with a standard TeX Live installation:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
