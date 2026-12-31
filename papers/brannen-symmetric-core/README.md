# The symmetric core of a simplex does not maximize projection-body volume: further counterexamples

Jaime Nistal · 29 December 2026, revised 31 December 2026 · Convex geometry

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** Zhen Wang’s [preprint of 29 December 2026](https://doi.org/10.5281/zenodo.25744298) already proves that Brannen’s centrally symmetric prediction fails in every dimension at least four. It was [public by 07:35 UTC](https://github.com/Yichenyu19/math/tree/5ffa0792fb96174b57f3ffdc4a7b8f56c0dcd2e4/preprints/2026-12-29/J0372), about 14½ hours before our first edition appeared. We missed it.

**Result.** Brannen’s centrally symmetric upper-bound prediction fails in every dimension at least four. Wang’s main family is the bipyramid over the lower-dimensional reference body. Wang also gives the products C₅ × C_{d−5} for d ≥ 10, where C_d is the reference body. Our examples differ from Wang’s in dimensions five to nine: a crosspolytope in dimension five and cube sections in dimensions six to nine. Above that we use products of reference bodies, which coincide with Wang’s in dimensions 10 and 11. In dimension four the two examples are affinely the same body, the regular crosspolytope. The paper does not settle dimension three or determine the true maximum.

**Original question.** [Brannen, *Volumes of projection bodies* (1996)](https://doi.org/10.1112/S002557930001175X) distinguishes this prediction from the one for all convex bodies, which is not treated here. [Henk’s product bound](https://doi.org/10.1007/s10473-025-0107-9) already gave counterexamples in sufficiently high dimensions.

**Version history.** This edition supersedes the [original preprint and sources](https://github.com/n1stal/conjecture-lab/tree/a7e5ffd2f9872763c0412b444229cb827eedc831/papers/brannen-symmetric-core).

**Review.** Independent AI reviewers checked the counterexamples, the analytic scope and the finite controls of the first edition. Claude Code (Claude Opus 5.6) compared this edition with the cited sources. The changes from the first edition are the title, the credits and the comparison with earlier work. The theorem and its proof are unchanged. An independent AI reader then compared the new credits with the cited sources, and we corrected the errors it found. The released TeX source has SHA-256 `d5bc659c182b90243bed601016b5f729d1e55c8dce3ef2bf04e578b8489171a5`.

**Disclosure.** This is an AI-authored preprint. AI systems developed the argument and drafted the manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) prepared this edition. There has been no human peer review or Lean formalization. We make no priority claim for the theorem.

## Reproduction

The PDF was built with Tectonic 0.17.0. The checker uses only the Python standard library. Run it with assertions enabled. Two lower-dimensional control sections must lose, and six witnesses in dimensions four to nine must win.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B check_brannen.py > build/observed.txt
cmp verification.txt build/observed.txt
```
