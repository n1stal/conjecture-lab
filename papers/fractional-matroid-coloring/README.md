# A Counterexample to the Fractional Coloring Conjecture for Intersections of Two Matroids

Jaime Nistal · 31 December 2026 · Combinatorics

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13759](https://aixiv.online/abs/2612.13759)

**Result.** Two matroids on 24 common elements need three colors in their intersection, while their fractional chromatic number is 24/13. The gap is 15/13, which exceeds one. A family of such gaps tends to 6/5. The ordinary integer conjecture remains open.

**Original question and prior work.** [Aharoni, Berger and Ziv, Conjectures 3.2 and 3.12](https://doi.org/10.1016/j.disc.2011.03.036) proposed the fractional bound and a related statement about 2-polymatroids with pair-shunning circuits representations. [Aharoni et al., version 1, §1.1](https://arxiv.org/abs/2612.35205v1) distinguish Conjecture 1.16 from the integer bound in Conjecture 1.10. This proof combines copies of the classical K₄ graphic and partition matroids, then increases both ranks by elongation. A weighted inequality for the two rank deficits prevents a common two-coloring. Edmonds’ polytope theorem gives the exact fractional optimum.

**Reading the polymatroid consequence.** In [Aharoni, Berger and Ziv, §3](https://www.sciencedirect.com/science/article/pii/S0012365X11001464), Conjecture 3.2 concerns intersections of two matroids. Conjecture 3.12 concerns 2-polymatroids represented by a matroid in which every circuit meets each pair at most once. Their Theorem 3.9 allows a larger gap without that restriction. Here a set belongs to the represented hypergraph exactly when taking both copies of each of its elements gives an independent set. Our representation is a direct sum of two layers, so this test is precisely common independence. A circuit stays in one layer and meets each pair at most once. The same covering numbers therefore apply to both conjectures.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The reviewer checked the block inequality, elongation, the integral and fractional optima, the limit and the scope of the polymatroid consequence. Two implementations examined all 64 splits of the six-edge block. The controls include 36 multiple-block coloring cases and 72 rank-density cases. The written proof covers all positive elongation parameters.

The reviewed source has SHA-256 `fa9640816176c77b80e166a53efe18ba6fedeab8c0da5ba8fdac28851d53c2c3`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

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
