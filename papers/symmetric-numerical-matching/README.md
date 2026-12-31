# Approximation hardness of symmetric numerical matching at every fixed arity: an alternative proof

Jaime Nistal · 31 December 2026 · Theoretical computer science

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS)

**Priority correction · 31 December 2026.** [Blake Stone’s manuscript of 28 December 2026](https://github.com/blakestone-x/math/blob/5d9981e17ffff2e22d6d830e01ae4f36422eabb8/Algorithms/Chen-Hall-Symmetric-Numerical-Matching-All-Arity-APX-20261228/README.md) already proves APX-completeness for every fixed k ≥ 3, also with unary weights and even when the target must equal the average tuple weight. A [companion file](https://github.com/blakestone-x/math/blob/5d9981e17ffff2e22d6d830e01ae4f36422eabb8/Algorithms/Chen-Hall-Symmetric-Numerical-Matching-All-Arity-APX-20261228/Numerical-Compiler-and-Perfect-Gap.md) proves a constant perfect-completeness gap for every fixed k ≥ 3. We missed this work in our first edition.

**Result.** The input is a target and k classes with the same multiset of positive integers. A legal tuple takes one item from each class and adds up to the target. For every fixed k ≥ 4, maximizing the number of disjoint legal tuples is APX-complete under PTAS-reductions, even with unary weights. The proof is an L-reduction from degree-three Maximum Three-Dimensional Matching with α = 42k²(k−1) + 8 and β = 1. It also gives a second proof of a constant gap between instances with a perfect matching and instances far from one, which Stone proved for every fixed k ≥ 3. Our proof does not cover a target that equals the average tuple weight.

**Original question and prior work.** [Chen and Hall, December 2026](https://arxiv.org/pdf/2612.24779v1#page=4) prove APX-completeness for three identical classes and state that approximation hardness is open for k ≥ 4. [Their August tutorial](https://arxiv.org/abs/2608.01256v1) already contains the pair compiler and the one-live-port separation used here. [Jung](https://doi.org/10.5281/zenodo.25560902) proves strong NP-completeness of the exact problem for every k ≥ 3, and pages 10–11 of version 1.0.2 leave the approximation question open. [Kann](https://doi.org/10.1016/0020-0190%2891%2990246-E) supplies the source problem. Both proofs use a bound on the loss at one port and an exact identity between the two optima. The gadgets differ: ours is k-uniform, and Stone’s is a 3-uniform prism with dummy padding.

**Version history.** This edition supersedes the [original preprint and sources](https://github.com/n1stal/conjecture-lab/tree/c0ec50f3bfb783c69eb96a2382a9d5a3c4ccd347/papers/symmetric-numerical-matching).

**Review.** An independent AI reviewer checked the complete final argument, including the role and locality filters, the numerical encoding, the shortage bound, both directions of the reduction and the gap. A separate reviewer audited the diagnostic code in isolation. Claude Code then read the full proof again before release and found no gap. The audited TeX source has SHA-256 `ccb356d3c2a45c1985fe8d3b72a413c37f32f7abdaf38f41d1ba68f65edd9268`. After the audit, one sentence was updated to name the tool that prepared this release. The mathematics is unchanged. The released TeX source has SHA-256 `9fb2f890b02a5f108f91b90f5fa92e091b92aba1b960edf37a58d05594f0dd2e`. For the priority correction, Claude Code (Claude Opus 5.6) compared this edition with the cited sources. The changes from the first edition are the title, the credits and the comparison with earlier work. The theorem and its proof are unchanged. An independent AI reader then compared the new credits with the cited sources, and we corrected the errors it found. The TeX source of this edition has SHA-256 `a35b946fee4b3ead2b04d37ba14f504796678f5a204a2404100d251594b7735e`.

**Scope of the checks.** The program lists every role multiset for k = 4 and k = 5 and finds exactly the 17 and 26 legal patterns among 20,475 and 1,221,759 candidates. It also checks the exact ranks and all private subsets of each filler for k = 4 to 12. These finite checks do not prove the statement for every k or test the full reduction.

**Disclosure.** This is an AI-authored preprint. Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and manuscript under Jaime Nistal’s direction. Claude Code (Claude Opus 5.6) checked the proof again, reproduced the diagnostics and prepared the release. There has been no human peer review or Lean formalization. The first priority search covered the cited sources, recent preprints, DataCite, World Research State and aiXiv and missed Stone’s work. The target is part of the input and need not equal the average tuple weight. The result says nothing about the min–max scheduling objective. We make no priority claim for the theorem.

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
