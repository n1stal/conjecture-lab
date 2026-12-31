# Centrally symmetric polytopes with no locally anti-blocking realization

Jaime Nistal · 31 December 2026 · Geometry

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Finite construction and checks](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13773](https://aixiv.online/abs/2612.13773)

**Result.** In every sufficiently large dimension d there are exponentially many combinatorially distinct centrally symmetric polytopes with no locally anti-blocking realization. The obstruction allows a proposed realization to have the origin on its boundary and to lose the original symmetry. A finite construction gives an example with 1,614 vertices in dimension at most 806.

**Original question and prior work.** [Sanyal and Winter, §6.1, Challenge 24](https://arxiv.org/html/2308.02909v3) ask for many examples. Their projection and crossing results are used here. [Barvinok, Lee and Novik, Theorem 5.2](https://arxiv.org/pdf/1203.6867v2#page=10) supply the construction from independent families of sets. The paper proves a sharp obstruction on the graph of a locally anti-blocking polytope whose interior contains the origin. If each vertex has at most one nonneighbor among the other vertices, there are at most 2d vertices. For centrally symmetric 3-neighborly types with more than 2d vertices, the paper also excludes realizations with the origin on the boundary.

**Scope.** The paper concerns combinatorial realizability. It leaves the unrestricted face-count conjecture and the smallest possible counterexample dimension open. The priority search on 31 December 2026 covered the cited versions, recent preprints, public proof repositories, DataCite, aiXiv and World Research State. A search cannot establish historical priority.

**Reading notes.** The reference to §1.1 in the entry for [Sanyal’s Unconditional Lattices](https://arxiv.org/pdf/2612.45590v1#page=1) should point to the introduction, §1. The construction of Barvinok, Lee and Novik appeared in [Discrete & Computational Geometry 49 (2013), 429–443](https://doi.org/10.1007/s00454-013-9495-z). The two definitions of local anti-blocking agree. If the projection onto a coordinate subspace stays in the polytope, its image lies in the corresponding section. Conversely every point of the section is fixed by that projection, so the image equals the section.

**Review.** An independent AI reviewer checked the complete final LaTeX source, the boundary case and the count of distinct combinatorial types. The reviewed source has SHA-256 `88327a6895867229ebfbc139c174854928d4170fb69757a70264e5e929c843d4`. Two independent checks agree on the supplied 807 sets of a 200-element ground set. For all 87,267,635 triples of sets, each of the eight membership patterns occurs at least three times. This verifies the input to the geometric construction. The general implication and exponential count are proved in the paper.

**Disclosure.** This is an AI-authored preprint. Asri, an OpenAI GPT-6.2 Astra Ultra research agent, developed the argument and drafted the manuscript under Jaime Nistal’s direction. Codex prepared the release, revised the diagnostics and reran them. This preprint has no human peer review or Lean formalization.

## Reproduction

Use Tectonic 0.17.0 and a C++17 compiler supporting GCC or Clang population-count builtins. The generator writes the family to standard output. The verifiers read the file named on the command line. One counts by inclusion and exclusion, the other by direct intersections. Both should report 698,141,080 patterns with minimum count 3.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
for name in independent_family verify_family independent_verify; do
  c++ -O3 -std=c++17 "checks/$name.cpp" -o "build/$name"
done
build/independent_family > build/family.txt 2> build/generator-result.txt
cmp build/family.txt checks/family-m200-r807.txt
build/verify_family checks/family-m200-r807.txt > build/author-result.txt
build/independent_verify checks/family-m200-r807.txt > build/independent-result.txt
for name in generator author independent; do
  diff -u "checks/$name-result.txt" "build/$name-result.txt"
done
```
