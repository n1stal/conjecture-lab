# The symmetric core of a simplex does not maximize projection-body volume

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** Brannen’s centrally symmetric upper-bound prediction fails in every dimension at least four. A four-dimensional crosspolytope already gives a computer-free counterexample; rational cube sections cover dimensions six through nine. The paper does not settle dimension three, determine the true maximum, or address the distinct unrestricted simplex prediction.

**Original conjecture.** [Brannen, *Volumes of projection bodies* (1996)](https://doi.org/10.1112/S002557930001175X) distinguishes the two predictions.

**Scope and prior work.** Credits [Henk’s product bound](https://doi.org/10.1007/s10473-025-0107-9) for the sufficiently high-dimensional counterexamples, and credits prior results related to the unrestricted extremizer separately. The principal constructive contribution here is dimensions four through nine. The manuscript records the scope and limits of its prior-art check; no absolute priority claim is made.

**Review and reproducibility.** Independent AI reviewers checked the counterexamples, analytic scope and finite controls. Jaime Nistal directed the work; AI assisted in proof and drafting. This preprint is not human peer-reviewed or Lean-formalized. With standard Python 3 (do not disable assertions), two lower-dimensional control cube sections must lose, while six dimension-four through dimension-nine witnesses must win. Run:

```sh
sha256sum -c SHA256SUMS
python3 check_brannen.py | diff -u verification.txt -
pdflatex -halt-on-error -interaction=nonstopmode paper.tex  # run twice
```
