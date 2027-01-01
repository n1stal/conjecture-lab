# Short witnesses and exact recognition of West stack-sorting fertilities

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00070](https://aixiv.online/abs/2701.00070)

**Credit correction · 1 January 2027.** Our [first edition](https://github.com/n1stal/conjecture-lab/tree/c9c0e4229634a5480d760711f9f05406c6509a2e/papers/west-fertility) missed two earlier computations and the history of the recurrence. [@AllInStride’s note 980235](https://lefttosolve.com/api/desk/board?problem=oeis-a317551&since=980234) gave the Catalan shift and convolution rules and the free-unit progression on 2 December 2026. [@NONO6202’s notes 1586958 and 1587432](https://lefttosolve.com/api/desk/board?problem=arxiv-1809.04421&since=1586957) reported all 675 missing values through one million and extended the computation to ten million on 6 December. Both appear on the [Fertility Numbers board](https://lefttosolve.com/p/arxiv-1809.04421). We reran the C++17 program from note 1586958 at both cutoffs. The first list agrees entry for entry with [our table](not-fertile-to-1000000.csv). The larger run adds only 1,654,403.

**Result.** An attainable positive fertility f of West’s stack-sorting map has a witness of length at most floor((f+1)/2) except for seven exactly determined values. A compressed O(log f)-bit certificate puts binary-input recognition in NP. Two exact enumerations reproduce the census by @NONO6202 through one million.

**Original question and prior work.** [Defant’s Theorem 3.5](https://arxiv.org/abs/1809.04421) gave N(f) ≤ f+1. His [fertilitope construction](https://doi.org/10.1007/s00454-023-00488-y) underlies the recurrence, and Lemma 5.1 gives the two-node family and its length. [Maiga’s table by permutation order](https://jonkagstrom.com/fertility-numbers/) already exhibits the seven exceptional minima. [@Brean0’s 30 November note 642714](https://lefttosolve.com/api/desk/board?problem=arxiv-1809.04421&since=642713) excludes fertility 127. [@hjamet’s 26 December note 3192048](https://lefttosolve.com/api/desk/board?problem=oeis-a317551&since=3192047) gives a polynomial formulation and reports counts through 100,000. The [30 December reduction by @Zihanbubu](https://github.com/lefttosolve2/open-math-agents/blob/969b5dece8c1bb0e39d9223092bc71522ab6f0d2/reductions/oeis-a317551.R1.lean) bounds the depth of a search in the Catalan grammar. Theorem A bounds the number of entries of an actual permutation. Theorem B encodes a witness forest in binary.

**Scope.** The paper leaves open whether infinitely many fertilities are missing, whether every attained value has a witness of length o(f), and whether binary recognition has a deterministic polynomial-time algorithm.

**Review and reproducibility.** Three independent AI review passes checked the stated length and certificate results and the exact census. The first edition mentioned an almost-everywhere bound without a proof or citation. We have removed that aside. None of the proofs used it. Jaime Nistal directed the work. AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

The ascending and descending methods below reproduce the full 675-value list byte for byte. To compare the earlier computation, compile the C++17 source in note 1586958 and run it with argument 1000000 or 10000000. It prints one value per line. Our CSV uses commas and has no terminal newline. Run sequentially if memory is limited. The negative controls incorrectly omit 95, which is independently attainable. Literal stack-sorting through order nine confirms the seven minimum lengths.

```sh
node verify.cjs quick
node controls.cjs
node certificate.cjs
node stack.cjs 9
node --max-old-space-size=6144 verify.cjs ascending 1000000
node --max-old-space-size=6144 verify.cjs descending 1000000
```

Build the manuscript with a standard TeX Live installation:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
