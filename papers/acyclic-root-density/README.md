# Density of acyclic roots on trivially perfect graphs

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** Answers all parts of Question 3.6 by Barton, Brown and Pike. The complex acyclic roots are dense in the plane, and the genuinely real roots are dense on the nonpositive real axis. The result already holds on connected trivially perfect graphs of diameter two, which is sharp. The polynomial counts vertex sets inducing forests, not edge sets.

**Original question.** [Barton–Brown–Pike, *Acyclic polynomials of graphs*, arXiv:2011.01735v3, Question 3.6](https://arxiv.org/pdf/2011.01735v3#page=32); see also [the journal version, p. 178](https://ajc.maths.uq.edu.au/pdf/82/ajc_v82_p146.pdf).

**Scope and prior work.** The original authors gave the general join identity and analyzed a related fixed-parameter family. Varying both clique parameters obtains all the closures here. The separate [extremal acyclic-root record](https://aixiv.online/problems/barton-brown-pike-question-on-extremal-acyclic-roots) treats a fixed-order quartic, not density; neighboring works treat coefficient unimodality or stability. No absolute priority claim is made.

**Review and reproducibility.** Independent AI reviewers checked the closure proof and literal controls. Jaime Nistal directed the work, with AI-assisted proof and drafting. This preprint is not human peer-reviewed or Lean-formalized. The proof is analytical. The Node checker uses exact counts from two distinct forest tests, a deliberate one-edge mutation, and rational sign and disk controls. The detached reviewer independently derived the closure argument using a different scaling and checked 314 literal graph instances.

```sh
sha256sum -c SHA256SUMS
node acyclic-root-check.js | diff -u receipt.json -
pdflatex -halt-on-error -interaction=nonstopmode paper.tex  # run twice
```
