# A common vertex in optimal weighted path packings of P5-free graphs

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2701.00001](https://aixiv.online/abs/2701.00001)

**Result.** In a nonempty connected graph with no induced five-vertex path, one vertex belongs to every optimal packing of at most k vertex-disjoint paths, simultaneously for every positive integer k. The weights on vertices are fixed and strictly positive. A packing maximizes the total weight it covers, and a single vertex counts as a path. The common vertex can depend on the weights.

**Original question and prior work.** [Gao and Shan, Problem 6](https://arxiv.org/abs/1907.13074v1) ask about unweighted longest paths. [W. J. Liu’s 2023 indexed thesis abstract](https://globethesis.com/?t=2530307070483624) already claims that specialization. Its full text was unavailable, so we make no priority claim for it. Earlier related results include [joins](https://doi.org/10.1016/j.dam.2019.03.022), [additional forbidden subgraphs](https://arxiv.org/abs/2409.07366v1) and [transversals of size at most three](https://arxiv.org/abs/2510.17312v2). The contribution here is the weighted statement with one vertex for every budget.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The reviewer checked the decomposition, path exchanges and simultaneous comparison of optimal forests. The exhaustive program covers 863,172 labeled graphs through order seven with 2,158,042 graph and weight combinations. At order seven it uses unit weights only. The targeted program checks 2,034 cases of the certificate condition on one quotient template. The general sample encounters none of those cases.

The reviewed source has SHA-256 `d9cf53a8b23c826f94ceba37fb9919a05e85f3a193e50753a2a154bc36058302`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

**Disclosure.** Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and drafted the manuscript under Jaime Nistal’s research direction. Codex prepared the release, revised the diagnostics and reran them. This preprint has no human peer review or Lean formalization.

## Reproduction

The PDF was built from the reviewed source with Tectonic 0.17.0. Use a C++17 compiler with GCC or Clang bit-count builtins. Compile each test separately with assertions enabled. Both sampling programs share the adjacent header. Their output includes progress on standard error. Each run should match the adjacent text file. Finite tests supplement the proof.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
for f in checks/*.cpp; do
  c++ -std=c++17 -O3 "$f" -o build/check
  build/check > build/observed.txt 2>&1
  diff -u "${f%.cpp}.txt" build/observed.txt
done
```
