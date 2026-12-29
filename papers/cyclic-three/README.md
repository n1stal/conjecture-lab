# A sharp, unattained volume bound for inscribed cyclic three-polytopes

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** For every vertex count at least six, a one-variable strictly log-concave optimization gives the exact volume supremum over inscribed realizations of the cyclic three-polytope. There is no stationary realization in this combinatorial type, and the sharp value is approached by a configuration with a square face.

**Prior work and scope.** See [Berman–Hanes, §5](https://doi.org/10.1007/BF01435416) for the question about relative maxima by combinatorial type, [Horváth–Lángi, Theorem 3](https://arxiv.org/abs/1402.6496) for the six-vertex prior obstruction, and [Hoehner–Ledford](https://arxiv.org/abs/2608.04392) for a bound in the unrestricted problem. This paper gives the exact value and nonattainment for the specified type; it does not classify unrestricted maximizers or claim first disproof of the general existence question.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument. The script provides finite geometry and algebra checks, not a proof of the theorem. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. Not human peer-reviewed or Lean-formalized.

Rebuild with `pdflatex -halt-on-error -interaction=nonstopmode paper.tex` twice. With NumPy, SciPy and SymPy installed, run `python3 check.py` and compare against [the reference output](checks.txt).
