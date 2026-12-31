# Optimal Expected Rates for Monotone Binary Learning

Jaime Nistal · 31 December 2026 · Learning theory

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Result.** A randomized binary learner can have nonincreasing expected error at every sample size and still attain the optimal VC rates. The same rule achieves expected error O(d/m) on realizable data and expected excess risk O(√(d/m)) for arbitrary data distributions, with VC dimension d and sample size m.

**Original question and prior work.** [Bousquet et al., COLT 2022, §4](https://proceedings.mlr.press/v178/bousquet22a.html) ask whether monotonicity permits these rates. Their [revised preprint, §6](https://arxiv.org/abs/2202.05246v3) gives a transformation with an additive loss of order √(log(m)/m). The new transformation combines the earlier validation architecture with a mixture of odd majorities, drawing on [Pestov’s work](https://arxiv.org/abs/2108.09733). The guarantee concerns expected binary classification risk under i.i.d. sampling and the measurability assumptions in the paper. It permits improper learners and makes no claim about monotone empirical risk minimization or multiclass rates.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The reviewer checked the odd-majority identities, mixture weights, validation update, adjacent sample sizes including initialization, and reduction to both VC rates. Both numerical programs reproduced their recorded diagnostics. Their floating-point output illustrates estimates in the proof and cannot establish the distribution-free inequalities.

The reviewed source has SHA-256 `104c1f0cc0d314b6517d2b7c659be2a60922191edb0ea8a70241398b2d657fa7`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

**Disclosure.** Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and drafted the manuscript under Jaime Nistal’s research direction. Codex prepared the release and reran the supplied checks. This preprint has no human peer review or Lean formalization.

**Diagnostic scope.** The validation program reports the observed ratios and slack on its test grid. It does not assert numerical thresholds for those ratios. The analytic estimates and constants are in the paper.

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
