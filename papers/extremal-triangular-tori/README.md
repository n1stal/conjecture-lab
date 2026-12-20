# The first two extremal triangular tori and a sharp spectral band at sublinear genus

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Exact certificate](torus-check.py)

**Result.** Among connected simple six-regular orientable toroidal graphs of order n, the cube of the cycle uniquely maximizes the least adjacency eigenvalue for n≥32; it loses at n=31. The unique runner-up has steps ±1, ±3, ±4 for n≥53, with a nonisomorphic tie at 52. The paper classifies all small exceptions to unique optimality of the cube. For arbitrary connected simple six-regular graphs of sublinear Euler genus, orientable or not, every fixed window centered in [−(34+14√7)/27, 6] has uniformly positive limiting normalized spectral mass, with an explicit bound; the interval is sharp.

**Prior work and scope.** The continuous three-term Newman polynomial extremum is due to [Campbell–Ferguson–Forcade (1983)](https://doi.org/10.1512/iumj.1983.32.32037). Altshuler's classification, earlier nanotube and graphene spectral laws, and the planar-cubic nanotube limit strategy (Kollár–Wei as described in [Sarnak's lecture, pp. 30–31](https://publications.ias.edu/sites/default/files/lecture_202_20Penn_20State_20Oct_2016.pdf.pdf#page=30)) are expressly credited. New claims concern finite-order six-regular extrema and uniform density in sparse Euler genus, not the older constant or method. No claim for finite Klein bottle extrema, interacting electrons, or named historical conjecture. Fresh priority check December 20, 2026, found no identical result; not an absolute guarantee.

**Verification.** Jaime Nistal directed the work; AI models developed the proof and wrote the manuscript. Three independent Astra 6.2 Ultra reviewers of the final strengthened scope checked the results and tried to falsify them, including the exact final source and correction of prior-work references. The eight-page PDF was built twice and reviewed. Root reproduced the standard-library Python certificate on all 31,265 simple lattice presentations at orders 7..200. Minimum certified winner/runner-up separating margins are 0.04440704261 at n=32 and 0.04101350140 at n=56. At n=52 distinct co-runners have 98 and 90 rooted closed four-walks. The exact standalone checker is also embedded in the TeX/PDF. Not Lean-formalized or independently human peer-reviewed.

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
python torus-check.py # Python ≥3.9, standard library
```

Exact release hashes:
```
b8d062e7a67b84ca593bd94de036eb26362ca42d87286610033d2c6d8be792e0  paper.tex
4d0de7eb1874a2c4e1d6f6ffd339f9eb6a0cae86a4914a627ac53ee720a9fc09  paper.pdf
976eb2db49010ebd858f0a99ea63c4d4a503d9b34eee7e480d9f2686ba44a6c1  torus-check.py
```
