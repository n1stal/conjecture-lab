# The odd midpoint of the uniform witness problem and a sharp small-witness threshold

Jaime Nistal · 31 December 2026 · Combinatorics

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13776](https://aixiv.online/abs/2612.13776)

**Result.** For each fixed s ≥ 2 and sufficiently large n, a family of 2s-element subsets in which each member has a missing intersection trace of size s has at most binom(n − 1, 2s − 1) members. More generally, for fixed uniformity r the star bound holds eventually if each member has some missing trace of size at most ⌊r/2⌋. This cap is sharp for r ≥ 3.

**Original question and prior work.** [Zixiang Xu, §3](https://arxiv.org/abs/2606.24776v1) asked whether a counterexample at the odd midpoint exists for infinitely many ground-set sizes. This paper rules that out. [Chao, Zixuan Xu and Zakharov](https://arxiv.org/abs/2602.17459v2) obtained the eventual bound below that midpoint and supplied the private-face method. The proof finds a dense class with one witness label and charges exceptional members to missing star extensions. The threshold uses earlier constructions by Xu and by [Ahlswede and Khachatrian, as restated by Tran and Xu](https://arxiv.org/abs/2606.23469v1). The theorem gives neither uniqueness at equality nor a sharp threshold for n.

**Reading notes.** [Chao, Xu, Yip and Zhang, Theorem 1.6](https://arxiv.org/pdf/2501.13850v2#page=3) give the cases s = 0 and s = d, and s = 1 for sufficiently large n. For r = 3 or 4 in Corollary 3, set d = r − 1 in [Tran and Xu, §1, p. 2](https://arxiv.org/pdf/2606.23469v1#page=2). The displayed Ahlswede–Khachatrian family uses four distinguished points. For n ≥ 2r its excess over a star is binom(n − 4, r − 3), equal to 1 for r = 3 and n − 4 for r = 4. In §4, Category 1, any member containing E would have to contain x as well. Its size would force it to be E ∪ {x}, which is excluded by the missing trace. This is why E cannot belong to the image of the private-face map.

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The reviewer checked the fixed and varying witness sizes, the injection of private faces and the accounting when a candidate hole is already occupied. The diagnostics sample labels and witnesses. The variable-size test samples 160 families per rank and selects one witness per edge. The final diagnostic checked 2,069 families with 21,438 members. All quantitative conclusions rely on the written proof.

The reviewed source has SHA-256 `baf63b1b96920ef722a43cca830c7cda59e2d8a4403f7fe65fc2625c9c6b2fa4`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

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
