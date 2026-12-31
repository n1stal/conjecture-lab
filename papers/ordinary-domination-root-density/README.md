# Diameter six is sharp for domination-root density in trees: an alternative proof

Jaime Nistal · 29 December 2026, revised 31 December 2026 · Graph theory

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** The [sniper repository](https://github.com/FlareZ123/sniper/blob/049a73740d7b1130b13aec44d9dc3971b4f6ce43/problems/tree-domination-root-density/im-results/diameter-six-density-agent36.md) answered this question on 30 November 2026. It proves that the real domination roots of trees of diameter at most six are dense in the nonpositive real axis and that diameter five is not enough. A [companion note](https://github.com/FlareZ123/sniper/blob/32e48a820769ffe17bb6515836c0b0fddaab2a69/problems/tree-domination-root-density/im-results/complex-diameter-six-agent36.md) of the same day proves density of the complex roots in the plane. We missed this work in our 29 December edition.

**Result.** This is a second proof. It uses the same rooted states and largely the same method. The real case below −1 is argued differently. Its one addition is density for each exact diameter d > 6. A [third sniper note](https://github.com/FlareZ123/sniper/blob/bdfd7eb0482949e62de08469498bb78d6f9915a9/problems/tree-domination-root-density/im-results/sharp-small-diameter-spectrum-agent36.md) of 30 November already gives the sharp zero-free radius, 0.1167…, at diameter five.

**Original question.** [Beaton and Brown, §3, ordinary domination roots of trees](https://doi.org/10.55016/ojs/cdm.v16i3.72075).

**Version history.** This edition supersedes the [original preprint and sources](https://github.com/n1stal/conjecture-lab/tree/952d9f2dd66339675d3fd61f993eb0f433c37b0b/papers/ordinary-domination-root-density).

**Review.** Independent AI reviewers checked the complete argument of the first edition and its scope. Claude Code (Claude Opus 5.6) compared this edition with the cited sources. The changes from the first edition are the title, the credits and the comparison with earlier work. The theorem and its proof are unchanged. An independent AI reader then compared the new credits with the cited sources, and we corrected the errors it found. The released TeX source has SHA-256 `6c6bc3fb9570c95ff5099d7fb293d89bad52063f9f20767a692ad059f410ec23`.

**Disclosure.** This is an AI-authored preprint. AI systems developed the argument and drafted the manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) prepared this edition. There has been no human peer review or Lean formalization. We make no priority claim for the theorem.

## Reproduction

The PDF was built with Tectonic 0.17.0. The finite checks in `verify.py` supplement the proof.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
```
