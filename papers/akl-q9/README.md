# The fourth-root scale for maximal supplements

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** For each sufficiently large finite abelian group of order n, the largest size up to which all nonempty solid subsets are guaranteed maximal supplements has order n^(1/4), with universal constants. This settles the asymptotic-order question uniformly across groups, not the exact leading constant.

**Original question and prior work.** [Alon–Kravitz–Larson, Theorem 5 and Question 9](https://doi.org/10.1016/j.jnt.2020.10.009). Alon–Kravitz–Larson already proved the (n/log n)^(1/4) guarantee and used safe-pair insertion in Theorem 6. The proof here removes the logarithmic loss via a finite seed and conditioned hard-core completion, and matches it by using a thin difference basis and one rogue point. Random-set Question 10 is distinct. A scoped prior-work recheck on 29 December 2026 found no directly overlapping earlier result; this is not an absolute priority claim.

**Review and reproducibility.** Independent AI review checked both proof directions and tested the conditional hard-core estimate plus split and nonsplit group constructions. The release preserves the R3 mathematical text and only updates presentation and attribution. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

The checker is dependency-free, covers 755 exact hard-core pair bounds, 103 cyclic solid obstructions, 48 group completions and all 4,095 nonempty partners in the order-12 fixture; negative controls distinguish false free-site bounds and nonsolid examples.

```sh
python3 check.py
```

Build the manuscript with a standard TeX Live installation:

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
