# A strict integrality-gap improvement for weighted matchoids without projective planes

Jaime Nistal · 31 December 2026 · Combinatorics

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2701.00088](https://aixiv.online/abs/2701.00088)

**Result.** For p ≥ 3 the worst-case gap of the natural weighted p-matchoid relaxation equals p − 1 + 1/p exactly when a projective plane of order p − 1 exists. In the absence of such a plane the paper proves a uniform improvement of at least 1/(10⁶ p¹⁰). At p = 7 this gives a counterexample to equality for every p.

**Original question and prior work.** [Lee, Sviridenko and Vondrák, §7, Conjecture 1](https://theory.stanford.edu/~jvondrak/data/matroid-parity-SICOMP.pdf) state an equality. [Cong and Zhao, Theorems 1.1 and 1.3 and Proposition 5.4](https://arxiv.org/abs/2609.21477v1) established the upper bound and exhibited tight examples from finite planes. This paper addresses the other direction, including the supremum over arbitrarily large finite instances. [Bruck and Ryser](https://doi.org/10.4153/CJM-1949-009-2) rule out order six. The exact gap at plane-free parameters and the separate p − 1 conjecture for global matroid intersection remain open here.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The final review covered the projection of the relaxation, contraction along a tight chain, the quantitative loss and the extraction of a finite plane. The controls include all 48 tested vertex-count and edge-count pairs with nonempty support, 319,770 palettes and 3,998 parameter checks.

The reviewed source has SHA-256 `421e5415b5e35b90c8d28ebc3c07cbf21cce34aab1f35d80b6bcea719a5af322`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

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
