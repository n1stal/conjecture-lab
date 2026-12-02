# Sharp variance gap for reflexive lattice polytopes

**Jaime Nistal, with Codex.** This package answers the dimension-independent question in Antoine Douai’s [Remark 3.13](https://arxiv.org/html/2611.41076v1#S3). Every positive-dimensional reflexive lattice polytope has normalized Ehrhart variance exceeding its dimension divided by 12 by strictly more than
$$
c_*=(1-\sum_{j\ge1}s_j^{-2})/12=0.05149496554045766\ldots,
$$
where the Sylvester sequence starts 2, 3, 7, 43, 1807, … . No polytope attains this infimum. Explicit reflexive simplices approach it. The fixed-dimensional minimizers and monotonicity asked for in Conjecture 3.12 are **not** determined here.

- [Written proof](PROOF.md)
- [Standalone mathematical statement](Challenge.lean)
- [Verified solution](Solution.lean)
- [Exact infimum and explicit approaching family](DouaiOptimal.lean)
- [Limit of the infima in increasing dimension](DimensionalLimit.lean)
- [Equivalence with the usual primal/polar definition](ConventionalReflexive.lean)
- [Source credits and licenses](THIRD_PARTY.md)

## Checking

The toolchain is Lean 4.36.0; Mathlib is pinned to commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Work in this directory:

```sh
lake exe cache get
lake build Solution Challenge
lake env lean ProbeChallenge.lean > Challenge.ast
lake env lean ProbeSolution.lean > Solution.ast
diff -u Challenge.ast Solution.ast
```

As customary for a comparator, `Challenge.lean` alone has a statement placeholder. It is not imported by the solution. `Solution.lean` proves the same statement with exactly the same raw mathematical definitions and calls `#print axioms` on it. No proof file relies on an extra axiom or a placeholder. No oracle, external solver certificate, `native_decide`, or computation about a bounded list of polytopes is used.

The challenge uses finite integral vertex and normal lists, tests equality of their hull and height-one halfspace description, counts actual lattice points in every dilate, and defines the Ehrhart numerator coefficientwise. The solver proves that numerator exists and is unique without assumption. The comparator tests the strict lower bound, numerical sharpness in the sense of an exact infimum, and a genuine polytope at distance less than any positive epsilon from that infimum. It does not merely check a prescribed example.

The author directed the work and is responsible for it. Codex researched, drafted, and formalized the argument. This is a machine-checked proof, not a claim of human review or author endorsement.
