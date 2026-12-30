# A sharp, unattained volume bound for inscribed cyclic three-polytopes

**Citation correction (30 December 2026).** The original edition cited the 2016 Theorem 3 of Horváth and Lángi in its final prior-work paragraph. After Gabriel Jarry-Bolduc identified a gap, the authors [corrected that theorem](https://arxiv.org/html/2612.43501v1). We withdraw that use of the theorem as a justification of the six-vertex prior obstruction. The sharp supremum, nonattainment and direct no-stationarity proof in this manuscript do not use it.

[Corrected PDF (30 December 2026)](https://conjectures.nist.al/papers/cyclic-three/paper.pdf?v=9297d201) · [Repository PDF](paper.pdf) · [Corrected LaTeX](paper.tex) · [Release checksums](SHA256SUMS). First edition: [historical PDF](https://github.com/n1stal/conjecture-lab/blob/d74a811176a2167991eab46828926e6d9fc73bcd/papers/cyclic-three/paper.pdf) and [historical LaTeX](https://github.com/n1stal/conjecture-lab/blob/d74a811176a2167991eab46828926e6d9fc73bcd/papers/cyclic-three/paper.tex).

**Result.** A 30 December 2026 correction concerns the first edition’s prior-work citation, not the theorem. For every vertex count at least six, a one-variable strictly log-concave optimization gives the exact volume supremum over inscribed realizations of the cyclic three-polytope. There is no stationary realization in this combinatorial type, and the sharp value is approached by a configuration with a square face.

**Prior work and scope.** See [Berman–Hanes, §5](https://doi.org/10.1007/BF01435416) for the question about relative maxima by combinatorial type and [Hoehner–Ledford](https://arxiv.org/abs/2608.04392) for a bound in the unrestricted problem. This paper gives the exact value and nonattainment for the specified type; it does not classify unrestricted maximizers or claim first disproof of the general existence question.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument. The script provides finite geometry and algebra checks, not a proof of the theorem. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. Not human peer-reviewed or Lean-formalized.

Rebuild with `pdflatex -halt-on-error -interaction=nonstopmode paper.tex` twice. With NumPy, SciPy and SymPy installed, run `python3 check.py` and compare against [the reference output](checks.txt).
