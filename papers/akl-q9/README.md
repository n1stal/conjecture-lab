# The fourth-root scale for maximal supplements

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS) · [aiXiv:2701.00021](https://aixiv.online/abs/2701.00021)

**Result.** For each sufficiently large finite abelian group of order n, the largest size up to which all nonempty solid subsets are guaranteed maximal supplements has order n^(1/4), with universal constants. This settles the asymptotic-order question uniformly across groups, not the exact leading constant.

**Original question and prior work.** [Alon–Kravitz–Larson, Theorem 5 and Question 9](https://doi.org/10.1016/j.jnt.2020.10.009). Alon–Kravitz–Larson already proved the (n/log n)^(1/4) guarantee and used safe-pair insertion in Theorem 6. The proof here removes the logarithmic loss via a finite seed and conditioned hard-core completion, and matches it from above. For the upper direction, [Graph Theory LLM Proofs by Lelarge, Natale, Oyallon, Rossi and Viennot](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/c924f422a64056b88d4b397b2e60a393d02516b5/attacks/2006.00534__02/output.md) had found solid sets of size (1 + o(1))n^(1/4) that are not maximal supplements in infinitely many finite abelian groups on 1 September 2026, and left the logarithmic factor open. The upper bound here uses the same idea as that note, a thin difference basis plus one outside point, and extends it to every large group. Random-set Question 10 is distinct. Our recheck on 29 December 2026 missed that note. We make no absolute priority claim.

**Review and reproducibility.** Independent AI review checked both proof directions and tested the conditional hard-core estimate plus split and nonsplit group constructions. The release preserves the R3 mathematical text and only updates presentation and attribution. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized. On 31 December 2026 Claude Code added the credit to the work above and rebuilt the PDF. The theorem and its proof are unchanged. An independent AI reader then compared the new credits with the cited sources, and we corrected the errors it found. The [previous edition](https://github.com/n1stal/conjecture-lab/tree/a7e5ffd2f9872763c0412b444229cb827eedc831/papers/akl-q9) is kept.

The checker is dependency-free, covers 755 exact hard-core pair bounds, 103 cyclic solid obstructions, 48 group completions and all 4,095 nonempty partners in the order-12 fixture; negative controls distinguish false free-site bounds and nonsolid examples.

```sh
python3 check.py
```

The PDF was rebuilt with Tectonic 0.17.0:

```sh
SOURCE_DATE_EPOCH=1798718400 tectonic --untrusted --outdir build paper.tex
```
