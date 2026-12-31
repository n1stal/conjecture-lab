# Recognizing Last-In Branch Leaves of Breadth-First Search in Chordal Graphs

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13865](https://aixiv.online/abs/2612.13865)

**Result.** On a connected chordal graph, an O(n⁵) algorithm decides whether a prescribed vertex can be a nonroot leaf of a last-in breadth-first search tree and constructs a witnessing order when possible. The parent of each nonfirst vertex is its last earlier neighbor. If a witness exists, there is one rooted at a neighbor of the prescribed vertex.

**Original question and prior work.** [Scheffler, Definitions 2.5 and 2.8 and Open Question 2](https://doi.org/10.26493/1855-3974.3238.2a8) asks for this decision problem on chordal graphs and highlights interval graphs as an unresolved subclass. The [earlier manuscript](https://arxiv.org/abs/2307.07279v1) gives background. [Beisegel et al.](https://arxiv.org/abs/2604.00691v1) optimize the number of leaves in first-in trees. The present algorithm concerns one specified vertex in a last-in tree.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The reviewer checked the rerooting lemma, greedy choices and construction of a full BFS order. One implementation covers connected labeled chordal graphs through order six. A separate implementation enumerates literal orders through order five, then samples larger inputs. Across that second run it examines 824,549 orderings.

The reviewed source has SHA-256 `fbf0e56601e257dc9ff5cbf33a7207c35312641058db21b2e1840ae72265770c`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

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
