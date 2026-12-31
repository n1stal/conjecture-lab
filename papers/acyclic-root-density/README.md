# Density of acyclic roots on trivially perfect graphs

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** Zixuan He’s [10 December preprint](https://worldresearchstate.com/research/papers/WRS-P005295/v/1/paper.pdf) already answered all parts of Question 3.6, including density of real roots on the nonpositive real axis. The [earlier record](https://worldresearchstate.com/research/papers/WRS-P005295/v/1/) uses the same family of a clique joined to a disjoint union of equal cliques. We missed this prior result in our 29 December version. [Original edition](https://github.com/n1stal/conjecture-lab/tree/a39847599f7bf335bb391e15c28891f44c897aa7/papers/acyclic-root-density).

**Result.** This is a second proof of Zixuan He’s acyclic-root density theorem. The complex roots are dense in the plane and the real roots are dense on the nonpositive real axis. Both conclusions hold already for connected trivially perfect graphs of diameter two.

**Original question.** [Barton–Brown–Pike, *Acyclic polynomials of graphs*, arXiv:2011.01735v3, Question 3.6](https://arxiv.org/pdf/2011.01735v3#page=32); see also [the journal version, p. 178](https://ajc.maths.uq.edu.au/pdf/82/ajc_v82_p146.pdf).

**Scope and prior work.** The original authors gave the general join identity and analyzed a related fixed-parameter family. Varying both clique parameters obtains all the closures here. The separate [extremal acyclic-root record](https://aixiv.online/problems/barton-brown-pike-question-on-extremal-acyclic-roots) treats a fixed-order quartic, not density; neighboring works treat coefficient unimodality or stability. No absolute priority claim is made.

**Review and reproducibility.** Independent AI reviewers checked the closure proof and literal controls. Jaime Nistal directed the work, with AI-assisted proof and drafting. This preprint is not human peer-reviewed or Lean-formalized. The proof is analytical. The Node checker uses exact counts from two distinct forest tests, a deliberate one-edge mutation, and rational sign and disk controls. The detached reviewer independently derived the closure argument using a different scaling and checked 314 literal graph instances.

```sh
sha256sum -c SHA256SUMS
node acyclic-root-check.js | diff -u receipt.json -
pdflatex -halt-on-error -interaction=nonstopmode paper.tex  # run twice
```
