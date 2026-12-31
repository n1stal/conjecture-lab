# Approximation hardness of symmetric numerical matching at every fixed arity

Jaime Nistal · 31 December 2026 · Theoretical computer science

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Result.** The input is a target and k classes with the same multiset of positive integers. A legal tuple takes one item from each class and adds up to the target. For every fixed k ≥ 4, maximizing the number of disjoint legal tuples is APX-complete under PTAS-reductions, even with unary weights. The proof is an L-reduction from degree-three Maximum Three-Dimensional Matching with α = 42k²(k−1) + 8 and β = 1. It also gives a constant gap between instances with a perfect matching and instances far from one.

**Original question and prior work.** [Chen and Hall, December 2026](https://arxiv.org/pdf/2612.24779v1#page=4) prove APX-completeness for three identical classes and state that approximation hardness is open for k ≥ 4. [Their August tutorial](https://arxiv.org/abs/2608.01256v1) already contains the pair compiler and the one-live-port separation used here. [Jung](https://doi.org/10.5281/zenodo.25560902) proves strong NP-completeness of the exact problem for every k ≥ 3, and pages 10–11 of version 1.0.2 leave the approximation question open. [Kann](https://doi.org/10.1016/0020-0190%2891%2990246-E) supplies the source problem. The new part is a k-uniform gadget whose loss at one port has an exact additive bound.

**Review.** An independent AI reviewer checked the complete final argument, including the role and locality filters, the numerical encoding, the shortage bound, both directions of the reduction and the gap. A separate reviewer audited the diagnostic code in isolation. Claude Code then read the full proof again before release and found no gap. The audited TeX source has SHA-256 `ccb356d3c2a45c1985fe8d3b72a413c37f32f7abdaf38f41d1ba68f65edd9268`. After the audit, one sentence was updated to name the tool that prepared this release. The mathematics is unchanged. The released TeX source has SHA-256 `9fb2f890b02a5f108f91b90f5fa92e091b92aba1b960edf37a58d05594f0dd2e`.

**Scope of the checks.** The program lists every role multiset for k = 4 and k = 5 and finds exactly the 17 and 26 legal patterns among 20,475 and 1,221,759 candidates. It also checks the exact ranks and all private subsets of each filler for k = 4 to 12. These finite checks do not prove the statement for every k or test the full reduction.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) checked the proof again, reproduced the diagnostics and prepared the release. There has been no human peer review or Lean formalization. The priority search on 31 December 2026 covered the cited sources, recent preprints, DataCite, World Research State and aiXiv. The target is part of the input and need not equal the average tuple weight. The result says nothing about the min–max scheduling objective. No historical priority claim is made.

## Reproduction

Run these commands from this directory. The release used Tectonic 0.17.0 and Python 3.13.16. The program needs NumPy 2.6.0 and SymPy 1.14.0. Run it with assertions enabled. It takes about ten seconds.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
mkdir -p build
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
python3 -I -B checks/verify.py > build/observed.txt
cmp checks/verify.txt build/observed.txt
```
