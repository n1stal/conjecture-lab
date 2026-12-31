# Trees with the same distinct positive eigenvalues and unbounded order ratios

[aiXiv:2612.13748](https://aixiv.online/abs/2612.13748) · [PDF](paper.pdf) · [LaTeX](paper.tex)

**Result.** Csikvári’s Conjecture 3.2 is false: the canonical tree with distinct positive eigenvalues √2, 2 and √6 has 17 vertices, but another tree with precisely those distinct positive eigenvalues has 21. Across a family of radicand sets the ratio of the competing order to the canonical order is unbounded, even when both trees have the largest possible diameter.

**Scope.** The sets of positive eigenvalues coincide; their multiplicities do not. This does not resolve Conjecture 3.1 about integer eigenvalues. The paper also answers Question 4 for two positive eigenvalues: √(n−1) and √n occur as the two largest eigenvalues of an almost-integral tree exactly for integers n ≥ 4. We do not claim a sharp maximum order for any individual radicand set.

**Clarification.** Question 4 is interpreted here for trees with at least two positive eigenvalues. The value n = 1 would give zero for the second eigenvalue. In the unbounded-ratio construction, the exact orders (competitor, canonical) are (26, 22) for k = 1 and (1,038, 418) for k = 2. These follow from the displayed order recurrence. The diameter bound is proved directly in the last paragraph of the construction.

**Prior work.** [Csikvári’s short note](https://csikvarip.web.elte.hu/shortintegrality.pdf) states Conjecture 3.2 and Question 4 in §4, p. 4. The [canonical construction](https://doi.org/10.1007/s10801-010-0218-8) and the spectral theory of level-regular trees are established; see [Rojo–Robbiano](https://doi.org/10.1016/j.laa.2006.07.011) and [Rojo–Medina](https://doi.org/10.1016/j.laa.2008.08.009). The contribution is the extremal comparison, not discovery of the 21-vertex tree or its spectrum.

**Verification.** Three independent AI reviews checked the proof and its scope. The paper was AI-authored under the research direction of Jaime Nistal. It is not human peer-reviewed or Lean-formalized.

**Reproduction.** Run `python3 check.py` (standard library) and `python3 direct.py` (SymPy 1.14.0) without Python’s optimization flag. The first uses exact matching counts and checks examples of the order recurrence. The second independently builds both explicit adjacency matrices and factors their characteristic polynomials. Outputs are included as `CHECKS.txt` and `DIRECT.txt`; the general conclusions use the written proof, not sampling. Run `sha256sum -c SHA256SUMS` to validate the release, or run `pdflatex paper.tex` twice to typeset the paper.
