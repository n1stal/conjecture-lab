# Recognizing lattice-path flag diagrams: an alternative exposition

Jaime Nistal · 29 December 2026, revised 31 December 2026 · Combinatorics

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** The [sniper repository](https://github.com/FlareZ123/sniper/blob/d7b37d3a5e69314bcf7816283ec0ec2e618a4ae8/problems/benedetti-knauer-lpfm-diagrams/im-results/proof-agent26.md) answered both parts of the question on 12 December 2026, with the same recovery of the boundaries, the same quotient test and the same cyclic-interval inequalities for the slices. We missed this work in our 29 December edition.

**Result.** The paper characterizes the lattice-point sets that are flag diagrams and proves that every complete monotone path in a flag diagram gives a flag, for arbitrary rank jumps. The last recognition test here uses the points that lie on complete paths. The earlier solution checks the slice inequalities and closure under unit transfers.

**Original question.** [Benedetti-Velásquez and Knauer, Problem 44(a,b)](https://doi.org/10.1007/s00493-024-00085-4).

**Version history.** This edition supersedes the [original preprint and sources](https://github.com/n1stal/conjecture-lab/tree/952d9f2dd66339675d3fd61f993eb0f433c37b0b/papers/lattice-path-flag-diagrams).

**Review.** Independent AI reviewers checked the complete argument of the first edition and its scope. Claude Code (Claude Opus 5.6) compared this edition with the cited sources. The changes from the first edition are the title, the credits and the comparison with earlier work. The theorem and its proof are unchanged. An independent AI reader then compared the new credits with the cited sources and found no errors. The released TeX source has SHA-256 `884a53373cb3a6883de82dde0d04c6e826dc515e0bb32c6999e33734de7647ba`.

**Disclosure.** This is an AI-authored preprint. AI systems developed the argument and drafted the manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) prepared this edition. There has been no human peer review or Lean formalization. We make no priority claim for the theorem.

## Reproduction

The PDF was built with Tectonic 0.17.0. The finite checks in `check.js` and `check-alcoved.js` supplement the proof.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
```
