# Diameter six is sharp for domination-root density in trees

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** The complex roots are dense in the plane and the actual real roots are dense in the nonpositive ray. Diameter six is the least fixed diameter that suffices for either assertion.

**Original question.** [Beaton–Brown, §3 ordinary domination roots of trees](https://doi.org/10.55016/ojs/cdm.v16i3.72075).

**Prior work and scope.** The known statements for arbitrary graphs or for related domination polynomials do not give this tree result. The exclusion at diameter at most five gives a certified punctured gap, not its sharp radius. The dated bibliography and comparisons in the manuscript delimit the claim; no assertion of absolute priority is made.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

Included reproducibility code: [`verify.py`](verify.py). Finite controls are not claims of formal verification; see the manuscript and script headers for exact scope and dependencies.

Rebuild the manuscript in this directory (run twice):

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```
