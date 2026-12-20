# Periodic symplectic billiards in Hexhouses and special octagons

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Exact certificate](billiards-certificate.py)

**Result.** Proves Conjectures 6.1 and 6.2 in Albers et al., [Polygonal symplectic billiards (2019 preprint)](https://arxiv.org/abs/1912.09404). Every nonsingular orbit in either family is periodic, including irrational starts, with uniform period bounds depending on the table. The construction extends to compatible rational pairs of tables. For the specific Hexhouse in Figure 15, the least periods are 4, 7, 12 and 28, including one isolated period-7 orbit in the positive component. An explicit asymmetric perturbation has a nonperiodic regular orbit. No claim is made for arbitrary polygons or arbitrary pairs.

**Prior work.** [Albers–Lander–Westermann](https://arxiv.org/abs/2402.12244) provide periodicity criteria and an individual octagon example; the full families are handled directly here. The broader complexity questions of [Tabachnikov](https://arxiv.org/abs/2602.12896) and the recent penthouse result ([Kang](https://doi.org/10.5281/zenodo.24810695)) are distinct. A public literature and forward-citation check on December 20, 2026 found no competing full proof of these two conjectures; this is not absolute priority assurance.

**Verification.** Independent AI review of the exact scope included a byte-identical independently rebuilt five-page PDF and phase-rectangle partition. The standard-library checker verifies 62 six-side transitions, 32 gauges, 144 quadruples, 23 terminal rectangles, the seven isolated period-7 points, and the asymmetric example. The root reran this checker. AI tools contributed to developing, drafting and checking the manuscript; this is neither Lean-formalized nor human peer-reviewed.

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
python billiards-certificate.py
```

Exact release SHA-256:
```
906f63e2ddce9a98fc3c004b47ef54684aa15ca0cb3d041811eb348050cd9832  paper.tex
7ed60d1a150990ff0cd3e3aa0190e83902b2349705cc65f947865c026a07aa00  paper.pdf
1a9cd900cb9d6ad8492ae5b366ef7179d8c7b6018c2364357073c2bf89b7bacb  billiards-certificate.py
```
