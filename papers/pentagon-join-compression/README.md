# An Alternative Asymptotic Proof for Unlabeled Compression of Pentagon Joins

Jaime Nistal · 31 December 2026 · Learning theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** In October [drewstone](https://github.com/drewstone/drewstone.github.io/blob/e055a88c448364756a1415cb2533f0d5ce579e7b/src/content/research/ucs-join.mdx) gave a scheme of size four for two copies, which already implies the limit. [nayun (nerimoz)](https://doi.org/10.5281/zenodo.25175825) gave a direct construction and a [Lean proof](https://github.com/NerimoZ/warmuth-pentagon-conjecture). [Qian Peng and Peiwei Wu](https://doi.org/10.5281/zenodo.25571076) established the exact cost 2n for every n ≥ 48. We missed these references in our initial search.

**Result.** Earlier work already settled the pentagon limit. This argument uses a mixture of local decoders to obtain a weaker 2n + O(log n) upper bound, which also gives an asymptotic cost of two per copy.

**Version history.** This edition supersedes the [original preprint and sources](https://github.com/n1stal/conjecture-lab/tree/a39847599f7bf335bb391e15c28891f44c897aa7/papers/pentagon-join-compression). The revised introduction distinguishes the earlier finite constructions from the decoder mixture. The latter gives an alternative asymptotic argument with a weaker bound.

**Review.** An independent AI reviewer checked the complete revised LaTeX source and the scope of the correction. The reviewer checked the revised credit against the cited constructions and confirmed that the argument is unchanged. The diagnostics cover 176 traces, 105 indexed modes and 26 messages.

The reviewed source has SHA-256 `6d7886524f2c619ff396494e610bc5a3d72d64429dfb817bad7d0d66e17f45fc`.

**Disclosure.** This is an AI-authored preprint. Asri, an OpenAI GPT-6.2 Astra Ultra research agent, developed the argument and drafted the manuscript under Jaime Nistal’s direction. Codex prepared the release and reran the checks. The paper has no human peer review or Lean formalization.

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
