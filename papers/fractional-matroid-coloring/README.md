# An Alternative Derivation of a Special Case of Fractional Covering Counterexamples

Jaime Nistal · 31 December 2026 · Combinatorics

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13759](https://aixiv.online/abs/2612.13759)

**Priority correction · 31 December 2026.** [Blake Stone’s 22 December 2026 counterexample](https://github.com/blakestone-x/math/blob/3deec2862c0c59b961c3c9d40a582581655bf0cf/Matroid-Intersection/fractional-plus-one-counterexample-1915/README.md) already disproved Aharoni–Berger–Ziv Conjectures 3.2 and 3.12 (and Aharoni et al. Conjecture 1.16) four days before Chuhang Ding, using a pair of seven-vertex simple connected graphs on eleven edge labels (fractional chromatic number 11/6, common chromatic number 3, gap 7/6). Companion notes committed the same day prove that eleven elements is smallest among all loopless graphic matroid pairs across all finite fractional regimes, including parallel edges ([graphic minimality](https://github.com/blakestone-x/math/blob/438a024d1d941e67e4aa4868ac38e4ae591b8d90/Matroid-Intersection/minimum-graphic-counterexample-1925/README.md)), and among all binary matroid pairs with common fractional chromatic number strictly below 2 ([binary minimality](https://github.com/blakestone-x/math/blob/438a024d1d941e67e4aa4868ac38e4ae591b8d90/Matroid-Intersection/minimum-binary-strict-fractional-1922/README.md)). Chuhang Ding’s [26 December preprint](https://doi.org/10.5281/zenodo.25656139) and [27 December revision](https://doi.org/10.5281/zenodo.25691710) gave larger-gap graphic families, and Theorem 7 of Ding’s revision gives our entire construction, including the 24-element example. Our second edition erroneously stated that Ding disproved the fractional conjecture first; this third edition corrects that attribution. We claim no new theorem, construction or method.

**Result.** This note derives a special case of Chuhang Ding’s covering theorem. Two matroids on 24 common elements require three colors in their intersection and have fractional chromatic number 24/13. The ordinary integer conjecture remains open in this paper.

**How the results match.** In [Ding’s Theorem 7, p. 5](https://github.com/dch-and-Elara/math/blob/be60fc050c5006149f862981284e98cb6e50ed11/common-forests/v2/paper/paper.pdf#page=5), set k = 2, t = 3e + 1 and a = b = e for any positive integer e. The threshold for two colors is 3e, so the common chromatic number is three. The fractional number is 6(3e + 1)/(10e + 3). The additive gap tends to 6/5 in this special case. Ding’s earlier common-forest construction achieves an additive gap tending to 11/9.

**Version history.** This third edition supersedes the [initial manuscript and files](https://github.com/n1stal/conjecture-lab/tree/514445f83d57fee98ceee188a615b54403686fe0/papers/fractional-matroid-coloring) and the [second edition crediting Ding](https://github.com/n1stal/conjecture-lab/tree/860330c665a6e6b13a406502ce6f9b53c43f950e/papers/fractional-matroid-coloring). It adds Blake Stone’s earlier 22 December 2026 disproof and removes the claim that Ding disproved the conjecture first. The mathematical argument and the diagnostic programs are unchanged.

**Original question and prior work.** [Aharoni, Berger and Ziv, Conjectures 3.2 and 3.12](https://doi.org/10.1016/j.disc.2011.03.036) proposed the fractional bound and a related statement about 2-polymatroids with pair-shunning circuits representations. [Aharoni et al., version 1, §1.1](https://arxiv.org/abs/2612.35205v1) distinguish Conjecture 1.16 from the integer bound in Conjecture 1.10. This proof combines copies of the classical K₄ graphic and partition matroids, then increases both ranks by elongation. A weighted inequality for the two rank deficits prevents a common two-coloring. Edmonds’ polytope theorem gives the exact fractional optimum.

**Reading the polymatroid consequence.** In [Aharoni, Berger and Ziv, §3](https://www.sciencedirect.com/science/article/pii/S0012365X11001464), Conjecture 3.2 concerns intersections of two matroids. Conjecture 3.12 concerns 2-polymatroids represented by a matroid in which every circuit meets each pair at most once. Their Theorem 3.9 allows a larger gap without that restriction. Here a set belongs to the represented hypergraph exactly when taking both copies of each of its elements gives an independent set. Our representation is a direct sum of two layers, so this test is precisely common independence. A circuit stays in one layer and meets each pair at most once. The same covering numbers therefore apply to both conjectures.

**Review.** An independent AI reviewer compared both of Ding’s versions with the second-edition TeX source (SHA-256 `021bdaa92ed193b67be13a6db47e8eb5e5b22b101aab0f8153a2105b6343af4a`) and checked the specialization and scope. For this third edition (the mathematical proof and diagnostic scripts are unchanged), an independent AI credit auditor checked the added Stone and Ding citations against Stone’s 22 December repository files and we applied every requested fix. The TeX source of this edition has SHA-256 `b5c1d07da96c57512b912f4da923476f60118823923f5e2e3c76b1ac1f19c6d9`. Both finite checks were rerun. They illustrate the example and do not establish the general theorem.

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
