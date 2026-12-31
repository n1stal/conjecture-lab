# Fixed-parameter recognition of proper color-line graphs

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Result.** A proper k-color-line graph has the edges of a properly edge-colored simple graph as its vertices, with two adjacent when the edges meet or have the same color, and at most k colors are used. For k ≥ 2, a deterministic algorithm recognizes these graphs in time k^(O(k²))·(n + m + 1) + O((k + 1)n³) and returns a colored root graph when one exists. So recognition is fixed-parameter tractable in k.

**Original question and prior work.** [Le and Pfender, Section 6, item 2](https://arxiv.org/abs/1511.01025v2) ask whether the problem is fixed-parameter tractable, also in the [journal version](https://doi.org/10.1016/j.dam.2019.06.002). They gave an algorithm whose exponent of n grows with k. Their partition criterion, counting argument, bound on the residual graph and final check are used here. The new step replaces their search for large cliques.

**Review.** An independent AI reviewer checked the complete final argument, including the counting bound, the forced color classes, the final verification on the original graph and the running time. A separate reviewer audited the diagnostic code in isolation. Claude Code then read the full proof again before release and found no gap. The audited TeX source has SHA-256 `47ccf04732f9daa1b13345348882e854c5876187a2b39ece08669e1ddb43568b`. After the audit, one sentence was updated to name the tool that prepared this release. The mathematics is unchanged. The released TeX source has SHA-256 `3949b191e68f200bab04012f5a0aba6f490f2f4a86915198d3ed5bb894d3f899`.

**Scope of the checks.** The program compares the algorithm with an unrestricted partition search on 1,460 small graphs and 10,845 queries. It also checks the counting bound on 360 generated colored graphs. These finite checks do not prove the general theorem or the running time.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) checked the proof again, reproduced the diagnostics and prepared the release. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. The result does not settle the complexity when k is not a parameter, or the recognition of color-line graphs with improper colorings. No historical priority claim is made.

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
