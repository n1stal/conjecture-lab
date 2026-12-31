# All orbit periods of symplectic billiards in a golden quadrilateral

**Result.** The symplectic billiard in the convex quadrilateral with vertices (0,0), (1,0), (2,2+sqrt(5)), (0,1) has exactly ten least periods. Five cycles of 208 open rectangles cover each orientation of the nonsingular phase space. Per orientation, five exceptional center orbits have least periods 3, 9, 39, 59, and 98; the ordinary periods are 12, 36, 156, 196, and 236. Every omitted rectangle boundary leads to a vertex, and the least common exponent is 1,352,988. Exact independent verifiers and rational and perturbed controls are included.

**Prior work and scope.** The rational Quad of [Albers et al., Theorem 3.1](https://arxiv.org/abs/1912.09404) is the precedent, also tested as a control. See [Albers–Tabachnikov](https://arxiv.org/abs/1708.07395) for the map and [Albers–Lander–Westermann](https://arxiv.org/html/2402.12244v2) for itinerary tiles. The present conclusion is for one specific affine type; it neither classifies all quadrilaterals nor claims historical priority for irrational periodic examples.

**Verification.** AI-authored under Jaime Nistal’s research direction. Three independent AI reviews examined the stated result. No human peer review or Lean formal verification is claimed.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [aiXiv:2612.13753](https://aixiv.online/abs/2612.13753)

[Chart itineraries and the rational control](ITINERARIES.md) · [Figure source for LaTeX](charts.pdf)

**Reproduction.** Run `python3 verify_seeds.py` and `python3 verify_split.py` with the Python standard library. Compare the outputs with [the seed receipt](seeds-receipt.txt) and [the splitting receipt](split-receipt.txt). The first program checks the rational quadrilateral and a perturbation of the golden quadrilateral. The figure is included in this directory and matches the [original illustration](../../research/preprint-figures/golden-quadrilateral-symplectic-periods/charts.pdf).

From this directory, check the release and build a local copy with TeX Live.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
pdflatex -halt-on-error -no-shell-escape -output-directory=build paper.tex
pdflatex -halt-on-error -no-shell-escape -output-directory=build paper.tex
```
