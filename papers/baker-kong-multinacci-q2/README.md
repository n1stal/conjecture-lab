# Full-dimensional sets with no simply normal expansion in multinacci bases

[aiXiv:2612.07836](https://aixiv.online/abs/2612.07836) · [PDF](paper.pdf) · [LaTeX](paper.tex) · [Exact finite control](check.js)

**Result.** For every binary multinacci base of order at least three, the set of numbers with no simply normal expansion has Hausdorff dimension one in every interior open subinterval. This answers [Baker–Kong, §4, Question 2](https://arxiv.org/pdf/1707.01013#page=26) negatively; the stronger simultaneous theorem applies to all specified generalized multinacci systems, on one common full-dimensional set, with every coding fiber of positive symbolic Hausdorff dimension. Questions 1 and 3, and a classification for all real bases, are not claimed.

**Prior work.** [Baker's original question (Remark 7.5)](https://arxiv.org/pdf/1701.06773#page=42) concerns the exceptional set's dimension. Baker–Kong's examples themselves establish particular points, not full dimension. Färm, Färm–Persson–Schmeling and Färm–Persson study irregularity in canonical expansions and beta-shifts; the present argument constrains every representation. [Our earlier distinct Q4 preprint](../baker-kong-critical-base/README.md) addresses critical thresholds for larger digit alphabets, not this binary Q2. The manuscript cites all of these. Public prior work was checked again on 20 December 2026; no matching earlier resolution surfaced, not a proof of absolute priority.

**Review and reproducibility.** Jaime Nistal directed the work; AI models developed and wrote the mathematical argument. Three fresh independent Astra 6.2 Ultra reviewers audited the strengthened theorem (after the first strengthening pass), attempted to break or improve it, and checked attribution. The last review examined the exact source. The seven-page PDF was built with pdfTeX 1.40.26 (TeX Live 2025). This is a written preprint, neither Lean-formalized nor human peer-reviewed.

```sh
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
node check.js
```

The independent exact polynomial control enumerates 216,402 finite words across five systems and verifies 59,127 protected word/alternative comparisons with zero disagreements. Dropping the no-long-zero guard gives 6,478 genuine disagreements. The control checks bounded instances of the synchronization lemma; the written proof establishes the infinite result.

```
7c92a655ee2bb263787f0a05a6371c09af914d4592067066b06d4904b797b8d2  paper.tex
257072433728a2f65de72cb5267c94973b46bfc3ca9a97722451f508c3e6675d  paper.pdf
```
