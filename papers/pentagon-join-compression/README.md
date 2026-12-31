# Asymptotically Optimal Unlabeled Compression for Joins of the Pentagon Class

Jaime Nistal · 31 December 2026 · Learning theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** In October [drewstone](https://github.com/drewstone/drewstone.github.io/blob/e055a88c448364756a1415cb2533f0d5ce579e7b/src/content/research/ucs-join.mdx) gave a scheme of size four for two copies, which already implies the limit. [nayun (nerimoz)](https://doi.org/10.5281/zenodo.25175825) gave a direct construction and a [Lean proof](https://github.com/NerimoZ/warmuth-pentagon-conjecture). [Qian Peng and Peiwei Wu](https://doi.org/10.5281/zenodo.25571076) established the exact cost 2n for all sufficiently large n. We missed these references in our initial search. [Original edition](https://github.com/n1stal/conjecture-lab/tree/a39847599f7bf335bb391e15c28891f44c897aa7/papers/pentagon-join-compression).

**Result.** Earlier work already settled the pentagon limit. This argument uses a mixture of local decoders to obtain a weaker 2n + O(log n) upper bound, which also gives an asymptotic cost of two per copy.

**Original question and prior work.** [Pálvölgyi and Tardos, Definition 5 and Conjecture 10](https://arxiv.org/abs/1811.12471v2) asked whether the limit exceeds two. The construction permits an improper decoder. The finite examples and the source of the pentagon class are theirs. [Work on representation maps for ample classes](https://arxiv.org/abs/2612.41877v1) concerns a different requirement. The existence argument gives neither exact finite sizes nor an efficient implementation.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The reviewer checked the local decoders, uniform choice of one decoder, reserve argument and asymptotic bound. Two implementations verify the missing source-table pairs (13, 8) and (22, 2). The diagnostics cover 176 local traces, 105 indexed modes and 26 messages.

The reviewed source has SHA-256 `c8affc217072645ccc298751230cbbe73d8a8468f579ebda06c8e849abb73161`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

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
