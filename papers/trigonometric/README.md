# Volume optimality of the regular trigonometric cyclic polytope

**Correction (30 December 2026).** The historical PDF and TeX below include an unsupported second sentence in Corollary 3 (the unrestricted equality classification). The prior structural theorem on which that sentence relied was corrected by [Horváth and Lángi](https://arxiv.org/html/2612.43501v1) after Gabriel Jarry-Bolduc identified a gap. We withdraw that sentence and the associated assertion of unrestricted classification, not the within-type theorems or the strict comparison answering their Problem 2.

[Historical PDF](paper.pdf) · [Historical LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** The 30 December 2026 correction withdraws the unrestricted equality classification in the historical PDF; the within-cyclic results and exclusion below stand. In every even dimension d ≥ 4, the regular trigonometric realization uniquely maximizes volume among inscribed realizations of its cyclic type for d+1 ≤ n ≤ d+4. For n ≥ d+5 it remains strictly optimal under single-vertex moves but simultaneous moves can increase volume. The sharp d+3 bound excludes cyclic unrestricted maximizers in those dimensions.

**Original questions and prior work.** See [Horváth–Lángi, Problems 1–2](https://arxiv.org/abs/1402.6496). The d+1 and d+2 cases agree with the known unrestricted results, and Medgyes already excluded the cyclic type in the d=4, n=7 unrestricted case. The manuscript distinguishes earlier structural and volume work from the sharp within-type cutoff. It does not establish an unrestricted classification at d+3 or for larger n, or an odd-dimensional analogue.

**Review and reproducibility.** Independent AI review checked the completed proofs and scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. Not human peer-reviewed or Lean-formalized. Rebuild with `pdflatex -halt-on-error -interaction=nonstopmode paper.tex` twice.
