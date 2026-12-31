# The first truncated eigenvalue is determined by the circumradius

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2612.12290](https://aixiv.online/abs/2612.12290)

**Priority correction · 31 December 2026.** [Blake Stone’s manuscript of 26 December 2026](https://github.com/blakestone-x/math/blob/338bada0a81ff02991be25345e8f90f49e3e6132/Geometry/Parini-Rossi-Salort-Truncated-Laplacian-Two-Conjectures-Perimeter-Diameter-20261226/manuscript.md) already proves Conjectures 4.1 and 4.2: the exact perimeter infimum, its nonattainment, the collapse of minimizing sequences, and the existence of a planar minimizer at fixed diameter. A [companion file](https://github.com/blakestone-x/math/blob/338bada0a81ff02991be25345e8f90f49e3e6132/Geometry/Parini-Rossi-Salort-Truncated-Laplacian-Two-Conjectures-Perimeter-Diameter-20261226/constant-width/manuscript.md) proves that the disk is the only planar maximizer at fixed perimeter, and that every other planar body of constant width d has eigenvalue strictly below π²/d². We missed this work in our first edition. It leaves Conjecture 4.3 open and does not contain the exact circumradius formula.

**Result.** Proves the generalized positive-LSC principal eigenvalue formula for minus the largest Hessian eigenvalue on bounded convex domains. The formula gives all minimizers at fixed diameter in every dimension, which answers Conjecture 4.3, and a second proof of Conjecture 4.2. Our proof of Conjecture 4.1 is essentially Stone’s. This is not about the ordinary Laplacian.

**Original question.** [Parini–Rossi–Salort, §4, Conjectures 4.1–4.3](https://doi.org/10.5565/publmat6622201).

**Prior work and scope.** Credits the published conjectures and Jung’s enclosing-ball theorem. The new step compares along rays from a limiting maximum point. It gives the upper bound, and so the exact eigenvalue in every dimension. The restriction to lines that it uses appears in the plane as Stone’s Lemma 2. The lower bound follows from the ball formula in the source paper. The manuscript says which statements Stone proved first. We make no priority claim for Conjectures 4.1 and 4.2 or for the uniqueness of the disk at fixed perimeter, and no assertion of absolute priority for the rest.

**Version history.** This edition supersedes the [first preprint and source](https://github.com/n1stal/conjecture-lab/tree/c9c0e4229634a5480d760711f9f05406c6509a2e/papers/truncated-laplacian-circumradius). It adds the credits above and removes forced page breaks. The theorems and proofs are unchanged.

**Review and reproducibility.** Independent AI review checked the completed mathematical argument and its scope. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. For the priority correction, Claude Code (Claude Opus 5.6) compared this edition with Stone’s manuscript and companion file. An independent AI reader then checked the new credits against the sources, and we corrected the errors it found. This preprint is not human peer-reviewed or Lean-formalized.

Rebuild the manuscript in this directory with Tectonic 0.17.0:

```sh
shasum -a 256 -c SHA256SUMS
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted paper.tex
```
