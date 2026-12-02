# Ouyang's unbounded avoiding-set problem

A recursive base-three construction produces matching-restricted sumsets on Z/pZ omitting at least k+1 residues whenever p≥4·9^k, even though the sizes of the two summands add up to more than p.

This answers the construction question posed in Section 5 of Minghui Ouyang, *On restricted sumsets with bounded degree relations*, and strengthens Remark 4.2 to arbitrarily many private shifts.

- [Full mathematical proof](PROOF.md)
- [Complete Lean proof](Solution.lean)
- [Challenge](Challenge.lean)
- [Comparator](comparator.json)
- [Source paper](https://arxiv.org/html/2503.09121v3)

The original remaining Lev conjecture for total cardinality at most p is not claimed solved.

**Verification:** Lean 4.36.0, pinned Mathlib, no sorry or custom axioms in Solution.lean. Independent AI audit passed; no human endorsement claimed.
