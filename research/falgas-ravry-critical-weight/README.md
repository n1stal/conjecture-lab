# The critical weight of separating union-closed families

[Read the four-page manuscript (PDF)](paper/critical-weight.pdf). The [typesetting source](paper/critical-weight.tex) and [formal statements](lean/FRPaper.lean) are included.

For a separating union-closed family of **m** subsets of an **n**-element set, fix a positive integer ℓ and let d = log₂ m. The ℓ-fold weight counts the ℓ-subsets in every member, with multiplicity. The proven leading-order lower bound is the **sum**

    m(d/2)^ℓ / ℓ!  +  n^(ℓ+1) / (ℓ+1)! .

The relative error may be taken as 3ℓ(ℓ+1)/d when d ≥ 2 and m ≥ d³, independent of n. Falgas-Ravry’s published constructions give the matching upper bound. The new argument removes the n−1 staircase rows, reserves their weight, and proves a trimmed Reimer inequality on the rows left over, without assuming that they are union-closed.

This resolves [Falgas-Ravry, EJC 18 (2011), P95](https://doi.org/10.37236/582), Conjecture 2 (p. 9) and its fixed-positive-order generalization, Conjecture 4 (p. 13). In Conjecture 4 the scale factor c(m) may vary without being bounded away from zero or bounded above. If “integer” is read to include ℓ=0, that boundary case is false; a separating chain is a formal counterexample. This is one theorem and its special case, **not two independent discoveries**. It does not solve Frankl’s half-frequency conjecture or Falgas-Ravry’s Conjecture 3.

## Verification

Lean 4.36.0; Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With Elan, Git and Python 3 installed, run from this directory:

```sh
lake update
lake exe cache get
lake env python3 verify.py
```

The script builds only the ten local sources, serially, from a fresh object directory. It uses `-DwarningAsError=true`, validates the source hashes, and requires the ten-line axiom report to match the included receipt. Fetching Mathlib's published cache is convenient but not logically necessary; it can be built from source instead. `SHA256SUMS` checks the entire bundle. The [fresh replay receipts](receipts/STRICT-RECEIPTS.log) list the module, SHA-256 of its source and object in the recorded environment, minimum available memory, and elapsed time. Object hashes identify the recorded build; they are not a portability guarantee.

| Formal statement | Module |
|---|---|
| Actual separating staircase and disjoint rising intervals | FRStaircase, FRRising |
| Down-set cardinality budget and trimmed Reimer bound on arbitrary subfamilies | FRDownset, FRTrim |
| Finite additive bound and explicit relative error | FRWeight, FRQuantitative |
| Uniform ground-size asymptotic | FRAsymptotic |
| Both paper parametrizations | FRPaper |
| Zero-order counterexample | FRZero |
| Axiom inventory of the main statements | FRCheck |

The only axioms reported are `propext`, `Classical.choice`, and `Quot.sound`. The original construction establishing sharpness is cited, not claimed to have been formalized here. See the [prior-work audit](PRIOR-ART.md) and [finite estimate with an optimization corollary](FINITE-ESTIMATE.md). This is an AI-assisted research draft, not editorial acceptance or peer review.
