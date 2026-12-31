# Subgraph complementation to chordal graphs is NP-complete

Jaime Nistal · 31 December 2026 · Theoretical computer science

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13855](https://aixiv.online/abs/2612.13855)

**Result.** Deciding whether reversing all adjacencies inside one vertex set can make a graph chordal is NP-complete, even on connected graphs of diameter two. The reduction from 3-SAT uses a five-cycle to enforce an independent set and wheels to constrain which vertices can be left out.

**Original question and prior work.** [Fomin, Golovach, Strømme and Thilikos, §7](https://doi.org/10.4230/LIPIcs.SWAT.2018.21) asked for the complexity of recognition with no limit on the size of the chosen set. [Koch, Pardal and dos Santos, §5](https://arxiv.org/abs/2502.15675v1) and [Gutiérrez and Pal, Table 1](https://arxiv.org/abs/2512.23687v2) record the open case. The latter give an algorithm on a restricted bipartite input class. Here the input need only be connected with diameter two.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The audit checked both implications of the reduction, the gluing argument and chordality recognition. The release checks test all 48 independent base assignments and the full construction for the 35 satisfying ones. A separate implementation tests both outcomes on 80 full assignments. Its base sampler draws the 48 ports individually so indices above 31 stay distinct.

The reviewed source has SHA-256 `1e46607744a87192d429caf4088d7663aea49799794d32cf2f946e46c482a81a`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

**Disclosure.** Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and drafted the manuscript under Jaime Nistal’s research direction. Codex prepared the release, revised the diagnostics and reran them. This preprint has no human peer review or Lean formalization.

## Reproduction

The PDF was built from the reviewed source with Tectonic 0.17.0. The checks use Node.js 26.13.1 with no external packages. The first line sent to Node defines the output function used by the original test environment. Each run should match the adjacent text file. Finite tests supplement the proof.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
for f in checks/*.js; do
  { printf '%s\n' 'const text = (...xs) => console.log(...xs);'; cat "$f"; } |
    node --permission --no-addons --disallow-code-generation-from-strings - > build/observed.txt
  diff -u "${f%.js}.txt" build/observed.txt
done
```
