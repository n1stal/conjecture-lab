# The sharp induced poset saturation dichotomy does not extend to forbidden families

**Jaime Nistal · AI-assisted mathematics (Codex)**

## Statement and scope

An induced \(\mathcal P\)-saturated family in the Boolean lattice \(2^{[n]}\) contains no induced copy of any member of a fixed family of finite posets \(\mathcal P\), but adjoining any missing set produces a copy of some member. Write \(\operatorname{sat}^*(n,\mathcal P)\) for the minimum size.

In Section 3, immediately following Theorem 3.3 of [Freschi, Piga, Sharifzadeh and Treglown, *The induced saturation problem for posets*](https://arxiv.org/html/2207.03974v4), the authors ask whether the sharp bounded-or-\(n+1\) alternative extends from a single forbidden poset to families.

**Theorem.** Let \(\mathcal P=\{V,\Lambda\}\), the two dual three-element forks. Then every induced \(\mathcal P\)-saturated family \(\mathcal F\) satisfies \(n\le 2^{|\mathcal F|}\). For every \(n\ge 2\), there exists such a family of exactly \(n\) elements. Consequently \(\operatorname{sat}^*(n,\mathcal P)\) tends to infinity, but is strictly less than \(n+1\) for every \(n\ge2\).

This answers the exact extension question negatively. It does **not** refute the original conjecture about a *single* forbidden poset, and it does not refute the weaker bounded-or-linear order-of-growth dichotomy for families.

## Fork-free families

Two sets are comparable if one contains the other. In a family of sets, comparability is reflexive and symmetric. It is transitive precisely when the family avoids induced copies of both forks: if \(A,B\) and \(B,C\) are comparable but \(A,C\) are incomparable, then \(B\) must lie above both or below both. Conversely either induced fork violates transitivity. Thus the fork-free families are disjoint unions of chains, with different chains pairwise incomparable.

## The upper bound

Use the antichain consisting of the \(n\) singleton subsets. It is fork-free. Adjoining the empty set makes a lower fork with two distinct singletons above; adjoining any set of at least two elements makes an upper fork with two distinct contained singletons below. This proves saturation and the size is exactly \(n\).

## Separation and the lower bound

Assume that a saturated family \(\mathcal F\) fails to distinguish two distinct ground-set elements \(i,j\). Every member then contains both or neither. The family is nonempty, since adding one set to the empty family cannot create a fork.

If some member contains both, choose an inclusion-minimal such member \(A\). Put \(X=A\setminus\{i\}\). This set is outside the family because it contains \(j\) but not \(i\). We claim that \(X\) and \(A\) have the same comparability relation to every member \(B\) of \(\mathcal F\).

If \(X\subseteq B\), then \(j\in B\), hence \(i\in B\), so \(A\subseteq B\). If \(B\subseteq X\), then \(B\subseteq A\). Conversely \(A\subseteq B\) implies \(X\subseteq B\). If \(B\subseteq A\), either \(i\notin B\), in which case \(B\subseteq X\), or \(i\in B\), in which case minimality gives \(B=A\) and comparability still holds.

If no member contains \(i,j\), choose an inclusion-maximal member \(A\) and put \(X=A\cup\{i\}\). This is again outside the family. If \(X\subseteq B\) then \(A\subseteq B\); if \(B\subseteq X\) then \(B\subseteq A\), because \(i\notin B\). Conversely if \(B\subseteq A\), then \(B\subseteq X\); if \(A\subseteq B\), maximality forces \(B=A\).

In both cases \(X\) is a new comparability twin of \(A\), comparable to \(A\) itself. Inserting a comparable twin preserves transitivity of comparability: any proposed failure can replace \(X\) by \(A\) and give a failure in the original family. Therefore the new family remains fork-free, contradicting saturation.

Consequently the \(n\) membership profiles of the ground-set elements across \(\mathcal F\) must be pairwise different. There are at most \(2^{|\mathcal F|}\) binary profiles, proving the lower bound. In particular no uniform finite bound on saturation numbers exists.

## Verification and prior work

The full proof is formalized in `Solution.lean` with the selected statements independently matched in `Challenge.lean`. The general separation dichotomy and its strengthening to a square-root lower bound predate this result and are not claimed as new. The new observation is the simultaneous dual-fork counterexample to the exact family extension. A focused literature search of the original and later induced-saturation papers did not locate a prior statement of this counterexample. The formalization is not human peer review.
