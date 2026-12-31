# The Alon–Defant equality on irredundance in direct products: an alternative exposition

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** Ximing Wang’s [8 December release](https://github.com/vexpaer/justsomepaper/releases/tag/alon-defant-multipartite-irredundance-v1.2.0) and [10 December deposit](https://doi.org/10.5281/zenodo.25058482) already give the full conjecture for arbitrary part sizes. Two earlier public proofs use the same tensor-rank and compression method: [Graph Theory LLM Proofs by Lelarge, Natale, Oyallon, Rossi and Viennot, 17 September 2026](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/0e9c5e440308f33ccac6becd1f58b47eaeb6f926/attacks_retry/1904.02595__00/output.md) and the [sniper repository, 2 December 2026](https://github.com/FlareZ123/sniper/blob/1d5f943e1c4fac1f678e313d959750fee96022aa/problems/burcroff-product-irredundance/im-results/rank-compression-unbalanced-agent51.md). We missed this work in our initial search. We make no priority claim for the theorem.

**Result.** Upper irredundance equals independence in every finite direct product of complete multipartite graphs. The equality was proved in Graph Theory LLM Proofs (17 September), then in sniper (2 December) and by Ximing Wang (8 December). This exposition treats arbitrary part sizes. The upper domination number is between those two invariants and therefore has the same value.

**Version history.** This edition supersedes the [original preprint and sources](https://github.com/n1stal/conjecture-lab/tree/a39847599f7bf335bb391e15c28891f44c897aa7/papers/alon-defant-irredundance). Wang also used the main proof method here. The revised abstract and introduction credit Wang’s proof, including the quotient argument and coordinate compression. This edition claims no new proof method.

**Review.** An independent AI reviewer checked the complete revised LaTeX source and the scope of the correction. The reviewer compared Wang’s proof with the quotient, coordinate compression and completion steps in this version. All three diagnostics are retained.

Claude Code later added the credits to the two earlier proofs. The mathematics is unchanged. An independent AI reader then compared the new credits with the cited sources, and we corrected the errors it found. The released source has SHA-256 `13343c4bc5b2e6102534d3f61f97b55b2642ede14924d1c82020542a1a391924`.

**Disclosure.** This is an AI-authored preprint. Asri, an OpenAI GPT-6.2 Astra Ultra research agent, developed the argument and drafted the manuscript under Jaime Nistal’s direction. Codex prepared the release and reran the checks. The paper has no human peer review or Lean formalization.

## Reproduction

The PDF was built with Tectonic 0.17.0. The checks use Node.js 26.13.1 with no external packages. The first line sent to Node supplies the output function used by some of the original scripts. Compare each run with the adjacent text file. Finite checks supplement the proof.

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
