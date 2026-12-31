# The complexity of recognizing bounded-degree dynamics at the unary and Boolean binary dependency bounds

Jaime Nistal · 31 December 2026 · Theoretical computer science

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13839](https://aixiv.online/abs/2612.13839)

**Result.** The input is a map on strings of length N over a fixed alphabet, described by circuits. The question is whether its state graph is isomorphic to that of a network on the same strings in which every cell depends on at most d cells. This is PSPACE-complete for d = 1 over every fixed alphabet with at least two symbols, and for d = 2 over the Boolean alphabet. Both results hold even when the input map is a permutation.

**Original question and prior work.** [Aracena, Bridoux, Gadouleau, Guillon, Perrot, Richard and Theyssier, Section 7](https://arxiv.org/abs/2511.11174v1) ask whether the problem is PSPACE-complete. Their Theorem 7 gives the PSPACE upper bound and coNP-hardness. They also show that Boolean permutations with two inputs per cell are affine, which we use. The source problem comes from [Perrot, Sené and Tapin](https://arxiv.org/abs/2503.04591v2), and the reversible computation follows [Bennett](https://doi.org/10.1137/0218053). [Yamamoto, December 2026](https://doi.org/10.5281/zenodo.25709117) answers a different question from the same paper, on networks whose whole state space is one cycle.

**Review.** An independent AI reviewer checked the complete final argument, including the reversible word, the clock, the isomorphism in the rejecting case and both bounds on cycle lengths. A separate reviewer audited the diagnostic code in isolation. Claude Code then read the full proof again before release and found no gap. The audited TeX source has SHA-256 `cc4cb07a4816b658836f035ea30dadc45a4513035db93b1406dec420e65ea161`. After the audit, a sentence and reference on Yamamoto’s theorem were added, a mention of separate unpublished work was removed, the search note was updated, and one sentence now names the tool that prepared this release. The mathematics is unchanged. The released TeX source has SHA-256 `05a86527d9328df203d5ecac3adee8ad8dcb4f2e818f955a9ff5e4c7f1f7ca8f`.

**Scope of the checks.** The program runs toy versions of the construction: 16,384 states exhaustively, 3,200 random states with invalid symbols or clocks, and 64 exact cycle lengths. It does not test the general size bounds, which rest on the written proof.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) checked the proof again, reproduced the diagnostics and prepared the release. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. This is a partial answer. The cases d ≥ 3 over bits and d ≥ 2 over larger alphabets remain open. No historical priority claim is made.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The program uses only the Python standard library. Run it with assertions enabled. It takes about a second.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/check.py > build/observed.txt
cmp checks/check.txt build/observed.txt
```
