# Proof of the Alon–Defant conjecture on irredundance in direct products

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Result.** In every finite direct product of complete multipartite graphs, the upper irredundance number, upper domination number and independence number coincide. The part sizes need not be equal. Adjacency in this product requires adjacency in every coordinate.

**Original question and prior work.** [Alon and Defant, Conjecture 1.2](https://arxiv.org/abs/1904.02595v1) include arbitrary complete multipartite factors. Their determinant method bounds the number of social vertices. This proof first factors out the span of lonely vertices, then compresses the coordinates while controlling agreement and weight. It also covers the balanced cases beyond their earlier argument. Related domination results are due to [Defant and Iyer](https://doi.org/10.1016/j.disc.2018.06.031) and [Burcroff](https://doi.org/10.7151/dmgt.2352).

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The reviewer checked the determinant quotient, fiber compression, extension of the downset and the unequal part sizes. The three programs examine fibers, tuples and small graphs. The final audit program checked 13,824 compressions and examined 1,485,804 subsets across 75 graph cases. The proof applies to the direct product only.

The reviewed source has SHA-256 `53f83cc4e7aed1663bff38dbc799f8cdc9d9182051b1fd2fe254f12a03bc25fd`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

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
