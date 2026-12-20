# Periodic planar spectral gaps and the optimal cell size near the upper edge

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Exact certificate](check.py)

**Result.** In each degree d = 3, 4, 5 and for every t in (0, 2d], there is a connected, simple, planar d-regular periodic graph whose unit-weight adjacency spectrum stays at least c_d t away from d−t and whose cell has at most C_d t^(−1/2) vertices. Its cyclic quotients are planar and regular for all sufficiently large covering degrees. The order t^(−1/2) is necessary even without planarity.

**Prior work and scope.** [Kollár–Sarnak (2021), Theorem 1 and p.36](https://arxiv.org/abs/2005.05379) settle qualitative cubic planar gappability and propose investigating higher regularities, not a named specific conjecture. [Mim](https://arxiv.org/abs/2612.17153) covers arbitrary degree with expander families, not planar periodic families. The lower bound's order is classical, from Fiedler's connectivity bound; the matching unit-weight planar construction is the contribution. [Weighted brush constructions](https://arxiv.org/abs/2606.06398) prescribe gaps by varying weights. These are not claims about polyhedral graphs, maximal gaps of isolated finite graphs or physical realizability. Fresh prior-work checks, December 20, 2026, found no matching earlier constrained theorem; this is not a guarantee of absolute priority.

**Verification.** Jaime Nistal directed the work; AI models developed the proof and wrote the paper. Three fresh independent Astra 6.2 Ultra reviewers audited the strengthened theorem, sought improvements and checked the exact corrected source. The root reproduced the exact Python/SymPy checker: 15 rational closed intervals, antiprism sign and negative control, two quintic gadget polynomials and gcd x−5, duplicate control, 16/16 nontrivial-phase determinants and 16/16 changed-energy rejections. The five-page PDF was built and checked. Not Lean-formalized or independently human peer-reviewed.

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
python check.py # Python 3 and SymPy
```

Exact release hashes:
```
aab791cc49bdd620640e422ebf4221975d0e78cdf0aafe254d8f996ad0f425e6  paper.tex
13bc37990359446c51dad123db374a62a3b20e0420aa594bdc1c9980b9f54664  paper.pdf
45d114d657f6186cfacaa090e503c83b53b2be01a2a6bab7e26b746ae353339c  check.py
```
