# Volume optimality of the regular trigonometric cyclic polytope

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** In every even dimension d ≥ 4, the regular trigonometric realization uniquely maximizes volume among inscribed realizations of its cyclic type for d+1 ≤ n ≤ d+4. For n ≥ d+5 it remains strictly optimal under single-vertex moves but simultaneous moves can increase volume. The sharp d+3 bound excludes cyclic unrestricted maximizers in those dimensions.

**Original questions and prior work.** See [Horváth–Lángi, Problems 1–2](https://arxiv.org/abs/1402.6496). The d+1 and d+2 cases agree with the known unrestricted results, and Medgyes already excluded the cyclic type in the d=4, n=7 unrestricted case. The manuscript distinguishes earlier structural and volume work from the sharp within-type cutoff. It does not claim an unrestricted volume classification for larger n or an odd-dimensional analogue.

**Review and reproducibility.** Independent AI review checked the completed proofs and scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. Not human peer-reviewed or Lean-formalized. Rebuild with `pdflatex -halt-on-error -interaction=nonstopmode paper.tex` twice.
