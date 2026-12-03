# The critical weight of separating union-closed families

[Manuscript with proof (PDF)](critical-weight.pdf) · [original 2011 paper](https://doi.org/10.37236/582) · [independent statement](Challenge.lean) · [proof entry point](Solution.lean)

For a separating union-closed family of m distinct sets on n points, fix a positive integer ℓ and put d=log₂m. The ℓ-fold weight counts the ℓ-element subsets in each member, with multiplicity. We prove that its minimum is asymptotic to the **sum**

    m(d/2)^ℓ / ℓ!  +  n^(ℓ+1)/(ℓ+1)! ,

uniformly in n. Falgas-Ravry's known constructions give the upper bound. His lower bound was the maximum of the two terms. The new lower proof deletes the n−1 distinct staircase rows first, then uses a trimmed form of Reimer's inequality on the remaining rows, which need not be union-closed.

This settles Conjectures 2 and 4 (pp. 9, 13) of Falgas-Ravry (2011) in their intended positive-order scope, including arbitrary varying c(m). These are a single family of results, not two independent discoveries. If “integer” is read to include ℓ=0, an explicit chain refutes that degenerate extension. Frankl's half-frequency conjecture and Falgas-Ravry's Conjecture 3 are different and are not proved here.

Comparator compares a single grouped statement. Its four claims are the explicit finite bound, the uniform asymptotic, fixed-c degree one, and the varying-c generalization. Its type spells out the original sets, operations, weight, scaling and limits without any project-specific surface definitions. Challenge imports Mathlib only. Its one intentional hole is not part of Solution. The source proof reconstructs the classical compression and the staircase rather than treating them as axioms. The degree-zero caveat and the quantitative uniform rate are proved separately in the same project.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. With Elan installed: run lake update, lake exe cache get, lake build, and lake comparator. The alternative replay.py checks the proof project and independently elaborates the Challenge, but is not a substitute for comparator. For a strict dependency-only replay, supply the colon-separated Mathlib dependency library paths in LEAN_DEPS_PATH.

See formalization.yaml for credits, substantial AI involvement, provenance, scope and limitations; [prior-work checks](PRIOR-ART.md) are not a guarantee of absolute priority. This package was prepared for review and is not evidence that Palomar has registered it.
