# Which reflexive polytopes minimize Ehrhart variance?

**Jaime Nistal, with Codex.** In every dimension $n\ge4$, the reflexive lattice polytope of greatest lattice-normalized volume attains the **least** Ehrhart variance. This proves the minimizer assertion of [Antoine Douai's Conjecture 3.12(2)](https://arxiv.org/html/2611.41076v1#S3.SS3). The comparison is with **all** reflexive polytopes, not just simplices or a computed sample. We do not claim uniqueness of the variance minimizer.

The identity of the largest-volume polytope is a [published theorem of Balletti, Kasprzyk and Nill](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/on-the-maximum-dual-volume-of-a-canonical-fano-polytope/36121F80310E40113B38A45B164C4967), not our discovery. What we prove in Lean is that their explicit simplex minimizes variance. For example, Douai calculated its variance **excess** above $n/12$ to be $13/252$ in dimension four and $31/602$ in dimension five. These values are the minima, and we give the formula for every dimension $n\ge4$.

* [Written proof of the fixed-dimensional minimizer](MINIMIZER.md)
* [Independent statement](Challenge.lean) · [Lean proof](Solution.lean) · [geometric theorem](GlobalMinimizer.lean)
* Earlier companion results: [monotonicity and attainment](MONOTONICITY.md) · [sharp dimension-independent infimum](PROOF.md)
* [Priority check](PRIOR_ART.md) · [Sources, credits and licenses](THIRD_PARTY.md) · [verification record](VERIFICATION.md)

**Exact statement.** Write $K_0=1$, $K_{i+1}=K_i(K_i+1)$ and $t_i=(K_i+1)^{-1}$. The minimum excess is $(1-\sum_{i<n-1}t_i^2+K_{n-1}^{-2})/12$. The extremizer is $\operatorname{conv}(0,d_1 e_1,\ldots,d_n e_n)-\mathbf1$, where $d_{i+1}=K_i+1$ for $0\le i<n-1$ and $d_n=2K_{n-1}$. The formal statement independently defines the height-one inequalities of that simplex and counts lattice points in every dilation. Its sole dimension condition $m\ge2$ means $n=m+2\ge4$.

The [additional kernel-checked corollary](Solution.lean) gives the exact decrease in successive minima: $r_n-r_{n+1}=1/(6K_n)>0$ for every $n\ge4$. Hence the weak monotonicity is actually strict throughout this range.

**Scope.** Douai also suggests that large volume forces a variance close to the optimum, without specifying a scale or tolerance. We do not claim a quantitative stability theorem. In particular, volume growing in absolute terms across dimensions is not sufficient: the lattice cross-polytope has volume $2^n$ in normalized units and $h^*(z)=(1+z)^n$, so its excess is $n/6$. Indeed its lattice points are graded by their $\ell_1$ norm; each coordinate contributes $1+2z+2z^2+\cdots=(1+z)/(1-z)$, and summing over all dilations contributes the final factor $1/(1-z)$.

**Reproduce.** Lean 4.36.0, mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake exe cache get
lake build Solution Challenge
lake env lean ProbeChallenge.lean > Challenge.ast
lake env lean ProbeSolution.lean > Solution.ast
diff -u Challenge.ast Solution.ast
```

The exercise's placeholder is isolated from the solution. Machine verification is not peer review or endorsement. Jaime directed the work; Codex contributed research, writing, and formalization.
