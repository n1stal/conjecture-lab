# Perfect Graph Sandwich Is NP-complete

Jaime Nistal · 31 December 2026 · Theoretical computer science

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13756](https://aixiv.online/abs/2612.13756)

**Result.** Deciding whether some perfect graph contains all required edges and avoids every forbidden pair is NP-complete. This remains true when the input includes a vertex whose removal makes the upper graph bipartite, together with a bipartition. The reduction from 3-SAT therefore needs no clique bound in the target problem.

**Original question and prior work.** The question concerns unrestricted perfect completions in the [graph sandwich model](https://doi.org/10.1006/jagm.1995.1047). [Cameron et al.](https://arxiv.org/abs/2404.10888) treated odd holes and even holes separately. [Bodirsky and Guzmán-Pro, version 2, §1 and Corollary 17](https://arxiv.org/abs/2510.09128v2) left the general case open while proving hardness for restricted targets. Here every permitted completion is already K₄-free. A component test on the nonneighbors of a single vertex makes it possible to enforce the clause and consistency constraints. The proof does not require the two input graphs to be perfect.

**Reading the completeness argument.** In the graph H on the two shores, each required edge has a new interior vertex as an endpoint. That vertex belongs to U. Occurrences are indexed by position, so each occurrence vertex lies on exactly one clause path, even if a literal repeats. Every conflict path has exactly one selected endpoint. Deleting N leaves each such path attached to one unselected occurrence. The remaining segments cannot join different pieces of a clause path.

**Published references.** See [Bodirsky and Guzmán-Pro, SODA 2026, pp. 2403–2418](https://doi.org/10.1137/1.9781611978971.85) and [Cameron et al., Discrete Mathematics 348 (2025)](https://doi.org/10.1016/j.disc.2024.114383).

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The reviewer checked the component criterion, both directions of the reduction, repeated literals, empty clauses, and why extra optional edges cannot repair a failed constraint. The author checks used 74 formulas. A separately implemented check covered 484 formulas and 5,768 assignments. The proof uses polynomial-time perfect graph recognition for membership in NP.

The reviewed source has SHA-256 `b9ed8e29709a6cc99ff676bab0381a9a4a0276ee089de1852a0b6b0fb3cd0f51`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

**Disclosure.** This is an AI-authored preprint. Asri is the name of the OpenAI GPT-6.2 Astra Ultra research agent that developed the argument and drafted the manuscript under Jaime Nistal’s direction. Codex prepared the release and reran the supplied checks. This preprint has no human peer review or Lean formalization.

**Diagnostic scope.** The independent program searches for odd holes through the distinguished vertex. For graphs on at most 12 vertices it also checks every vertex subset for an odd hole or odd antihole, and requires the two tests to agree on both positive and negative instances.

## Reproduction

The PDF was built from the reviewed source with Tectonic 0.17.0. The checks use Node.js 26.13.1 with no external packages. The first line sent to Node supplies the output function used by some of the original scripts. Compare each run with the adjacent text file. Finite checks supplement the proof.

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
