# Fixed-parameter recognition of proper color-line graphs: an alternative exposition

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** [Blake Stone’s manuscript of 30 December 2026](https://github.com/blakestone-x/math/blob/476c032b9db41e68a16755d8517dbadcc320114e/Graph-Theory/LePfender-ColorLineGraphs-Q1-Q2-Q3-Q4-RecognitionAndObstructionTheory-20261230/manuscript.tex) already proves that recognition is fixed-parameter tractable in k, with the same idea and a better dependence on n. Stone also proves that recognition is NP-complete when k is part of the input, that recognition with an unrestricted number of colors is NP-complete, and that for each fixed k the minimal forbidden induced subgraphs have bounded size. We missed this work in our first edition.

**Result.** A proper k-color-line graph has the edges of a properly edge-colored simple graph as its vertices, with two adjacent when the edges meet or have the same color, and at most k colors are used. For k ≥ 2, a deterministic algorithm recognizes these graphs in time k^(O(k²))·(n + m + 1) + O((k + 1)n³) and returns a colored root graph when one exists. So recognition is fixed-parameter tractable in k.

**Original question and prior work.** [Le and Pfender, Section 6, item 2](https://arxiv.org/abs/1511.01025v2) ask whether the problem is fixed-parameter tractable, also in the [journal version](https://doi.org/10.1016/j.dam.2019.06.002). They gave an algorithm whose exponent of n grows with k. Their partition criterion, counting argument, bound on the residual graph and final check are used here. A count of common closed neighbors replaces their search for large cliques.

**Version history.** This edition supersedes the [original preprint and sources](https://github.com/n1stal/conjecture-lab/tree/6350a99f0555a84276f30730c5cb3eeabd19b964/papers/proper-color-line-graphs).

**Review.** An independent AI reviewer checked the complete final argument, including the counting bound, the forced color classes, the final verification on the original graph and the running time. A separate reviewer audited the diagnostic code in isolation. Claude Code then read the full proof again before release and found no gap. The audited TeX source has SHA-256 `47ccf04732f9daa1b13345348882e854c5876187a2b39ece08669e1ddb43568b`. After the audit, one sentence was updated to name the tool that prepared this release. The mathematics is unchanged. The released TeX source has SHA-256 `3949b191e68f200bab04012f5a0aba6f490f2f4a86915198d3ed5bb894d3f899`. For the priority correction, Claude Code (Claude Opus 5.6) compared this edition with the cited sources. The changes from the first edition are the title, the credits and the comparison with earlier work. The theorem and its proof are unchanged. An independent AI reader then compared the new credits with the cited sources and found no errors. The TeX source of this edition has SHA-256 `c67830536bf77b43cc4d25c70000a57dacd15b486eea822b2b57e8eecbf772d4`.

**Scope of the checks.** The program compares the algorithm with an unrestricted partition search on 1,460 small graphs and 10,845 queries. It also checks the counting bound on 360 generated colored graphs. These finite checks do not prove the general theorem or the running time.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) checked the proof again, reproduced the diagnostics and prepared the release. There has been no human peer review or Lean formalization. The first priority search covered the cited sources, recent preprints, DataCite, World Research State and aiXiv and missed Stone’s work. This paper does not treat the complexity when k is not a parameter, or color-line graphs with improper colorings. We make no priority claim for the algorithm.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The program uses only the Python standard library. Run it with assertions enabled. It takes about ten seconds.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/verify.py > build/observed.txt
cmp checks/verify.txt build/observed.txt
```
