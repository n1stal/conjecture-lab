# Short witnesses and exact recognition of West stack-sorting fertilities

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Release checksums](SHA256SUMS)

**Result.** An attainable positive fertility f of West’s stack-sorting map has a witness of length at most floor((f+1)/2) except for seven exactly determined values. A compressed O(log f)-bit certificate puts binary-input recognition in NP. Two exact enumerations classify all fertility values through one million.

**Original question and prior work.** [Defant, Fertility Numbers and Fertilitopes](https://doi.org/10.1007/s00454-023-00488-y). See also [Defant’s original witness bound](https://arxiv.org/abs/1809.04421), Theorem 3.5. Defant’s fertilitope grammar and N(f) ≤ f+1 are prior work; Maiga’s direct permutation-order enumeration is a different bound. The census here concerns fertility values, not permutation orders. No claim is made about infinitude of missing fertilities, o(f) length for every attained value, or a deterministic polynomial-time test for binary input. A scoped prior-work recheck on 29 December 2026 found no directly overlapping earlier result; this is not an absolute priority claim.

**Review and reproducibility.** Three independent AI review passes checked the stated length and certificate results and the exact census. The final manuscript keeps those reviewed claims separate from further asymptotic witnesses and enumeration complexity. Jaime Nistal directed the work; AI assisted with proof development, drafting and review. This preprint is not human peer-reviewed or Lean-formalized.

The independent ascending and descending methods reproduce the full 675-value list byte for byte. Run sequentially if memory is limited. The negative controls incorrectly omit 95, which is independently attainable. Literal stack-sorting through order nine confirms the seven minimum lengths.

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
