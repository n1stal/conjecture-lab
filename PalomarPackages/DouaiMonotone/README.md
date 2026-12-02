# Douai's monotonicity conjecture for Ehrhart variance

**Jaime Nistal, with Codex.** The minimum excess of the Ehrhart variance above dimension/12 is a weakly decreasing sequence of positive rational numbers as dimension increases. This proves [Antoine Douai's Conjecture 3.12(1)](https://arxiv.org/html/2611.41076v1#S3.SS3).

The underlying comparison is stronger: **every** reflexive polytope in dimension $n\ge2$ has excess at least that of an explicit Sylvester simplex in dimension $n+1$. The upper bound from the Sylvester simplex in the same dimension therefore squeezes the true optimum into an interval of width $1/(6s_n(s_n-1))$, where $s_1,s_2,\ldots=2,3,7,43,\ldots$. The classification of minimizers in fixed dimension, asked for in part (2), is **not** proved.

- [Written proof of the monotonicity conjecture](MONOTONICITY.md)
- [Companion proof of the sharp positive limiting constant](PROOF.md)
- [Independent mathematical statement](Challenge.lean) and [verified solution](Solution.lean)
- [Source credits and licenses](THIRD_PARTY.md) and [verification record](VERIFICATION.md)

## Checking

Lean 4.36.0, Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Starting in this directory:

```sh
lake exe cache get
lake build Solution Challenge
lake env lean ProbeChallenge.lean > Challenge.ast
lake env lean ProbeSolution.lean > Solution.ast
diff -u Challenge.ast Solution.ast
```

The standalone challenge only supplies finite integer vertices and height-one normals describing the same convex body. Its Ehrhart coefficients are defined by the ordinary lattice counts in every dilation. Its one proof placeholder is deliberately isolated from the solution. Machine verification is not a claim of independent human peer review or endorsement by the source author.

Human author and responsible maintainer: Jaime Nistal. Codex researched, drafted, and formalized the proof.