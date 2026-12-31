# Universal reachability of quantum Nim positions

Jaime Nistal · 31 December 2026 · Theoretical computer science

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13842](https://aixiv.online/abs/2612.13842)

**Result.** A quantum Nim position is a finite set of ordinary positions, and a quantum move applies two ordinary moves at once and keeps every outcome that is legal. Every nonempty finite set of positions can be reached exactly, up to extra empty heaps, from one ordinary position by a polynomial number of quantum moves. For m target positions, no intermediate step has more than O(m²) positions. As a consequence, optimal play in demi-quantum Nim stays PSPACE-hard when the starting superposition is reachable from an ordinary game. With heaps of size zero or one, this promise problem is PSPACE-complete.

**Original question and prior work.** [Burke, Ferland and Teng, Conjecture 8.3 in Section 8.3.2](https://arxiv.org/abs/2011.03704v1) state the hardness conjecture. [Their 2021 paper](https://arxiv.org/abs/2101.07237v2) proves hardness for arbitrary supplied superpositions, which we use. [Their 2022 paper](https://doi.org/10.4230/LIPIcs.FUN.2022.11) has a reachability result for a different game, Undirected Geography. [Dorbec and Mhalla](https://arxiv.org/abs/1701.02193v2) introduced the framework. [Scholten, Westerbaan and Samardjiska](https://arxiv.org/abs/2607.06550v1) study a different quantum model.

**Review.** An independent AI reviewer checked the complete final argument, including the selection of a row, the forced choices, the legality of every quantum move, the width bound and the reduction. A separate reviewer audited the diagnostic code in isolation. Claude Code then read the full proof again before release and found no gap. The audited TeX source has SHA-256 `3ab525a9bb54998e3573b67f20700db037fab7cc9eb53d3385a8d3ad5d3fe418`. After the audit, one sentence was updated to name the tool that prepared this release. The mathematics is unchanged. The released TeX source has SHA-256 `02395f3432857f212abb4a77390348b42fb961b52f8ddbace80303868b4e0231`.

**Scope of the checks.** The program plays the construction on 1,258 small target sets, move by move, and compares the final superposition exactly. It makes 4,464,381 transitions between positions. These finite checks do not prove the general statement.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) checked the proof again, reproduced the diagnostics and prepared the release. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. The hardness concerns optimal play after the superposition is prepared, not from the ordinary starting position. The separate open question in Section 8.1 of the 2020 paper is not addressed. No historical priority claim is made.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The program uses only the Python standard library. Run it with assertions enabled. It takes about five seconds.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/check.py > build/observed.json
cmp checks/check.json build/observed.json
```
