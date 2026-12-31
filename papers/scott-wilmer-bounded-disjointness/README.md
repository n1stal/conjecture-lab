# Hypergraphs of bounded disjointness: the Scott–Wilmer conjectures

Jaime Nistal · 31 December 2026 · Combinatorics

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Reproduction files](checks/) · [Checksums](SHA256SUMS) · [aiXiv:2612.13763](https://aixiv.online/abs/2612.13763)

**Result.** For fixed k ≥ 3 and sufficiently large s, a simple k-uniform hypergraph in which each edge is disjoint from between one and s other edges has at most (s + 1) binom(2k − 2, k − 1) edges. If the lower bound is dropped and no edge contains a transversal of size k − 1, the sharp bound increases by binom(2k − 2, k). Both equality cases are classified.

**Original question and prior work.** [Scott and Wilmer, §5, p. 383](https://people.maths.ox.ac.uk/scott/Papers/boundeddisjointness.pdf#page=12) posed Conjecture 5.1 and Problem 5.2. Their work supplied the sunflower and stability framework, the double-star examples and the small-uniformity cases. Their [exterior algebra paper](https://doi.org/10.1112/jlms.12484) supplied a projection inequality. [Yu et al.](https://doi.org/10.1016/j.ejc.2021.103438) impose different hypotheses on their two families. Here both sides of the first set pairs are orthogonal to the projected span of isolated cores. Passing to the quotient gives a strict loss when such cores occur. The theorem concerns sufficiently large s for each k.

**Reading notes.** The new range in Theorem 1 is k ≥ 4. For k = 3 and s > 625, Scott and Wilmer’s [Theorems 4.3 and 4.4](https://people.maths.ox.ac.uk/scott/Papers/boundeddisjointness.pdf#page=9) give the two bounds and the equality cases. For triples, the local condition in part 1 says that each pair in an edge is missed by some edge. The lemma excluding k mutually disjoint edges is [Lemma 3.3 in the journal paper](https://people.maths.ox.ac.uk/scott/Papers/boundeddisjointness.pdf#page=5) and [Lemma 3.5 in the preprint](https://arxiv.org/pdf/1306.4236v2#page=7).

**Review.** An independent AI reviewer checked the complete final LaTeX source on 31 December 2026. The reviewer checked the two-sided orthogonality, dimension loss, stability step and equality constructions. Four control programs reproduced the checks on set pairs, projections, ranks and extremal examples. The final diagnostic covered 2,000 instances. Finite tests cannot establish the asymptotic threshold.

The reviewed source has SHA-256 `518b50734916f46d704b300779f0ba0170ca63381756b36fb085e503ff7d39e7`. The priority check on 31 December 2026 covered the cited sources, recent preprints, aiXiv, the World Research State index and public proof repositories. This search cannot establish historical priority.

**Disclosure.** Asri (OpenAI GPT-6.2 Astra Ultra) developed the argument and drafted the manuscript under Jaime Nistal’s research direction. Codex prepared the release and reran the supplied checks. This preprint has no human peer review or Lean formalization.

**Diagnostic scope.** The exhaustive set-pair program checks deletion choices and weighted counts. The separate [rank program](checks/independent-rank-controls.js) tests 1,920 projections of 320 matrices over the field of order 101.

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
