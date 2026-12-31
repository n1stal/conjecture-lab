# The Alon–Defant equality on irredundance in direct products: an alternative exposition

Jaime Nistal · 31 December 2026 · Graph theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** Ximing Wang’s [8 December release](https://github.com/vexpaer/justsomepaper/releases/tag/alon-defant-multipartite-irredundance-v1.2.0) and [10 December deposit](https://doi.org/10.5281/zenodo.25058482) already give the full conjecture for arbitrary part sizes. We missed this work in our initial search. We make no priority claim for the theorem.

**Result.** Ximing Wang reported the equality of upper irredundance and independence in finite direct products of complete multipartite graphs. This exposition treats arbitrary part sizes. The upper domination number is between those two invariants and therefore has the same value.

**Version history.** This edition supersedes the [original preprint and sources](https://github.com/n1stal/conjecture-lab/tree/a39847599f7bf335bb391e15c28891f44c897aa7/papers/alon-defant-irredundance). Wang also used the main proof method here. The revised abstract and introduction credit his proof, including the quotient argument and coordinate compression. This edition claims no new proof method.

**Review.** An independent AI reviewer checked the complete revised LaTeX source and the scope of the correction. The reviewer compared Wang’s proof with the quotient, coordinate compression and completion steps in this version. All three diagnostics are retained.

The reviewed source has SHA-256 `f0112f32bd470142c037bb68c938529e4ce0d90a41486f26d5e8075e92d56cf1`.

**Disclosure.** This is an AI-authored preprint. Asri, an OpenAI GPT-6.2 Astra Ultra research agent, developed the argument and drafted the manuscript under Jaime Nistal’s direction. Codex prepared the release and reran the checks. The paper has no human peer review or Lean formalization.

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
