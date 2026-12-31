# Optimal Expected Rates for Monotone Binary Learning

Jaime Nistal · 31 December 2026 · Learning theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13761](https://aixiv.online/abs/2612.13761)

**Priority correction · 31 December 2026.** We missed Shu Yang’s earlier solution in the initial literature search. His [first version, 27 December](https://doi.org/10.5281/zenodo.25679794), Theorem 1 and Corollary 9, and [second version, 29 December](https://doi.org/10.5281/zenodo.25725976), Theorem 6 and Corollary 14, give both optimal VC rates and the general transformation. This answers the expected-rate questions in [Bousquet et al., §4](https://proceedings.mlr.press/v178/bousquet22a.html). We make no priority claim.

**Result.** Shu Yang established these rates and the same order of comparison with an arbitrary base learner. This alternative proof uses a mixture of two odd-majority rules and one variance-sensitive test. For a class of VC dimension d and a sample of size m, the expected error on realizable data is O(d/m) and the expected excess risk on arbitrary data is O(√(d/m)).

**Version history.** This edition supersedes the [original preprint and sources](https://github.com/n1stal/conjecture-lab/tree/a39847599f7bf335bb391e15c28891f44c897aa7/papers/optimal-monotone-binary-learning). The abstract, introduction and Section 5 now credit Yang. Section 5 compares Yang’s randomized orientation and four validation comparisons with the proof here. The original paper is also preserved as [aiXiv version 1](https://aixiv.online/abs/2612.13761v1).

**Review.** An independent AI reviewer checked the complete revised LaTeX source and the scope of the correction. The review covered both earlier versions, the proof clarifications and the unchanged theorem. Both numerical programs reproduced their recorded outputs. They illustrate estimates in the argument and cannot establish the distribution-free inequalities.

The reviewed source has SHA-256 `c309663e952fc76f73f6b52f43358ef7162c583f41b124bd691a04c8f6be8fb9`.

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
