# Monopolar recognition is NP-complete one vertex from bipartite graphs

Jaime Nistal · 31 December 2026 · Theoretical computer science

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13825](https://aixiv.online/abs/2612.13825)

**Result.** A graph is monopolar if its vertices can be partitioned into an independent set and a disjoint union of cliques. We prove that recognizing monopolar graphs is NP-complete even when the graph becomes bipartite after deleting one vertex, and that vertex is given. Every bipartite graph is monopolar, so the threshold is sharp. Unless P = NP, there is no XP algorithm in the odd cycle transversal number. We also prove that extending a partial partition is NP-complete on bipartite graphs with only two preassigned vertices.

**Original question and prior work.** [Mandal and Rai, November 2026, Section 6](https://arxiv.org/abs/2611.33362v1) propose parameterizing by the distance to classes where recognition is easy. They do not single out bipartite graphs. [Farrugia](https://doi.org/10.37236/1799) proved general hardness. [Churchley and Huang](https://doi.org/10.1002/jgt.21755) treated triangle-free graphs, [Le and Nevries](https://doi.org/10.1016/j.tcs.2014.01.032) treated triangle-free planar graphs of maximum degree three, and [Yolov](https://arxiv.org/abs/1604.00905v2) treated 3-colourable comparability graphs. [Philip and Sridhara](https://arxiv.org/abs/2410.06337v2) gave algorithms for the distance to claw-free graphs.

**Review.** An independent AI reviewer rederived the complete proof and compared both reductions with exhaustive truth tables on 80 separate formulas. A separate reviewer audited the diagnostic code in isolation. Claude Code then read the full proof again before release and found no gap. The audited TeX source has SHA-256 `268437a0927e7df2d56286338fde6717602c945430aae7ba6a6261d362677aa1`. After the audit, one sentence and reference on Yolov’s theorem were added, the search note was updated, and one sentence now names the tool that prepared this release. The mathematics is unchanged. The released TeX source has SHA-256 `0eaec64b14650cdaf1b878a97def6b6bddcf4e613875ee44dc84761bd7c3a063`.

**Scope of the checks.** The program checks all 16 gate tuples, complete bipartite blocks with 2 to 6 vertices per side, the forcing gadget, and 422 full constructed graphs. These finite checks do not prove the general reduction.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) checked the proof again, reproduced the diagnostics and prepared the release. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. The result does not settle other distance parameters. No historical priority claim is made.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The program uses only the Python standard library. Run it with assertions enabled. It takes about twenty seconds.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/verify.py > build/observed.txt
cmp checks/verify.txt build/observed.txt
```
