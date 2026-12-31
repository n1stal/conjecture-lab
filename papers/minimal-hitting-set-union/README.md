# The Sharp Asymptotic Constant for the Union of Small Minimal Hitting Sets

Jaime Nistal · 31 December 2026 · Combinatorics

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13863](https://aixiv.online/abs/2612.13863)

**Result.** For every fixed rank r ≥ 2, the maximum size of the union of all inclusion-minimal hitting sets of size at most k is asymptotic to c(r) kʳ. The coefficient is c(r) = ((r − 1)/r)^(r−1) / r!. The proof separates private witnesses by how many low-degree vertices they contain and bounds the remaining groups by a weighted set-pairs inequality.

**Original question and prior work.** [Damaschke and Molokov, Proposition 13, Theorem 16 and §6](https://www.cse.chalmers.se/~ptr/hskernel.pdf) supplied the lower construction and asked for the leading factor. The coefficient agrees with their construction and the earlier rank-two result. [Kratsch and Wahlström, Theorem 8](https://doi.org/10.1145/3390887) discuss the related edge bound. Here the quantity being maximized counts distinct vertices. The error depends on r, and the result gives no exact finite-k classification.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The reviewer checked the reduction of rank, private-edge charges, padding and the weighted inequality. In the independent replay 2,355 of 3,167 budget cases were feasible. The lower-bound diagnostic counts combinatorial terms in the construction.

The reviewed source has SHA-256 `ab466e72ae864274af506d79a5f3d88351766a2d7418c40f91f0b78211652e8e`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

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
