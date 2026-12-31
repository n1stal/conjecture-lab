# Proof of Kato–Kosuda–Tokushige’s stronger product inequality

Jaime Nistal · 31 December 2026 · Inequalities

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13766](https://aixiv.online/abs/2612.13766)

**Result.** Kato, Kosuda and Tokushige’s Conjecture 2 holds for every integer r ≥ 3 and every nonnegative real r-tuple. Equality holds exactly when all entries are equal. The proof includes zero coordinates, product one and entries on opposite sides of one.

**Original question and prior work.** [Kato, Kosuda and Tokushige, pp. 4–6](https://n-tokushige.github.io/x/MI_final.pdf#page=5) state the two polynomials and the stronger conjecture, previously checked through r = 11. [Shimizu and Tokushige, version 1, §§1–2](https://arxiv.org/abs/2609.33187v1) prove Conjecture 1 and supply the logarithmic setup, curvature argument and grouping method. A comparison of finite geometric sums extends the two-block inequality to all positive inputs. A derivative argument and Hölder’s inequality address the remaining boundary cases.

**Reading notes.** Theorem 1 uses integer r ≥ 3 and nonnegative real inputs, including zero coordinates. Equality holds exactly when all coordinates agree. In §6 the logarithms stay fixed as γ decreases to one from above. Dividing the reversed grouping inequality by γ − 1 and taking the limit gives a weak inequality between derivatives. The derivative on the grouped side is strictly positive by the two-block lemma. This supplies strictness for nonconstant positive tuples with product one.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The reviewer compared the theorem with the original statement and checked the reduction, the single crossing of the comparison polynomials, both boundary regimes and all equality conditions. The included exact arithmetic program reproduced 1,600 tuple checks and 4,600 block checks. Only the supplied program is included in this replay.

The reviewed source has SHA-256 `c75582d1123ce59a5a59476d8e4731f1db0b796af53dbf4cabea39d632171f2a`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

**Disclosure.** Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and drafted the manuscript under Jaime Nistal’s research direction. Codex prepared the release and reran the supplied checks. This preprint has no human peer review or Lean formalization.

**Diagnostic scope.** The original generator samples correlated rational inputs. An added deterministic sweep covers all 1,688 unordered tuples of lengths 3 to 7 over {0, 1/3, 1/2, 1, 2, 3}, including equality and product-one cases.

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
