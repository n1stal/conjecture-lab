# Treewidth and positive semidefinite forcing of Steiner triple incidence graphs: an alternative proof

Jaime Nistal · 29 December 2026, revised 31 December 2026 · Graph theory

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** A. Vázquez Velasco proved both equalities earlier, in Wave 32.6 of [kiwi-math-slopdrop, version 2.0.0, 12 December 2026](https://doi.org/10.5281/zenodo.25137867). That result covers every v ≥ 3 and is reported there as checked in Lean. We missed this work in our 29 December edition.

**Result.** For every Steiner triple system on v ≥ 7 points, the incidence graph has treewidth and positive semidefinite zero forcing number exactly v − 2. This is a second proof. The earlier lower bound uses a haven of order v − 1. This one uses a reduced tree decomposition and a short case analysis. The forcing set is the same.

**Original question.** [Deaett and Hall, Question 5.1](https://arxiv.org/pdf/1708.07741#page=11). The positive semidefinite minimum rank is not computed here.

**Version history.** This edition supersedes the [original preprint and sources](https://github.com/n1stal/conjecture-lab/tree/952d9f2dd66339675d3fd61f993eb0f433c37b0b/papers/steiner-incidence-treewidth).

**Review.** Independent AI reviewers checked the complete argument of the first edition and its scope. Claude Code (Claude Opus 5.6) compared this edition with the cited sources. The changes from the first edition are the title, the credits and the comparison with earlier work. The theorem and its proof are unchanged. An independent AI reader then compared the new credits with the cited sources and found no errors. The released TeX source has SHA-256 `6204dc324af385b39504594d6c70eb139c7f531ba99ba76a30c9ebbfce53ab83`.

**Disclosure.** This is an AI-authored preprint. AI systems developed the argument and drafted the manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) prepared this edition. There has been no human peer review or Lean formalization. We make no priority claim for the theorem.

## Reproduction

The PDF was built with Tectonic 0.17.0. The finite checks in `verify.js` supplement the proof.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
```
