# A Polynomial-Time Algorithm for Tree 3-Spanners of Chordal Graphs

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13851](https://aixiv.online/abs/2612.13851)

**Result.** A polynomial-time algorithm decides whether a connected chordal graph has a spanning tree that puts the endpoints of every original edge at distance at most three. It constructs such a tree whenever one exists. The direct implementation uses O(n⁷) time and O(n⁵) storage.

**Original question and prior work.** [Brandstädt, Dragan, H.-O. Le and V. B. Le](https://doi.org/10.1016/S0304-3975(03)00424-9) posed the question and proved the clique-hull description in Lemma 13. [Ahn et al.](https://doi.org/10.1016/j.disc.2022.112985) treated a subclass. [Chan et al.](https://arxiv.org/abs/2612.37827v1) refute an earlier general decomposition and prove NP-completeness on unrestricted graphs. For chordal inputs the expanded cliques retain the running-intersection property. The algorithm represents compatible leaf assignments by implications and combines them along a clique tree.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The reviewer checked the propagation of clique centers, consistency on overlaps, the implication systems and the complexity bound. The independent program ran 4,063,170 local interface checks over 317,100 labels. It does not implement the complete algorithm. The raw data from an earlier 130-case comparison were unavailable and are excluded from the reproduction claim.

The reviewed source has SHA-256 `9e051bf60eec37dadd2af27d15b59085b13fc22f8a0a493a317b2ee5e2ca9f84`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

**Disclosure.** Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and drafted the manuscript under Jaime Nistal’s research direction. Codex prepared the release and reran the supplied checks. This preprint has no human peer review or Lean formalization.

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
