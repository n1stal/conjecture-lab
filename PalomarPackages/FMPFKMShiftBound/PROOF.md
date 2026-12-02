# A necessary correction to the shift bound in FMP Conjecture 6.9

**Jaime Nistal; AI-assisted mathematical derivation and Lean verification (OpenAI Codex and Dot).**

## Result and scope

Ferroni–Morales–Panova, [*Skew shapes, Ehrhart positivity, and beyond*](https://doi.org/10.1112/plms.70204), Conjecture 6.9, [arXiv:2503.16403v3 §6.2](https://arxiv.org/html/2503.16403v3#S6.SS2), asks for a representation
$$
N!\Omega(P_{\lambda/\mu};t)=\sum_{a\in R}\prod_{i=0}^{\lambda_1}(t+i)^{a_i},
\qquad \sum_{i=0}^{\lambda_1}a_i=N,
$$
where \(N=|\lambda/\mu|\), \(\lambda_1\geq\ell(\lambda)\), and \(R\) is a multiset of compositions (nonnegative exponent vectors).

**The stated shift bound is false.** Every straight square \(\lambda=(d^d)\), \(\mu=\varnothing\), for \(d\geq3\), is a counterexample. More generally its shift bound must be at least \(2d-2\).

This is a correction to the printed bound, not a disproof of the broad Fomin–Kirillov–Macdonald-type representation problem with a larger bound. It does not dispute the already established Ehrhart positivity of straight or skew shapes. Indeed, for a square the classical MacMahon product has factors with shifts up to \(2d-2\).

## The elementary negative-root obstruction

Let \(P\) be a finite poset with order polynomial \(\Omega_P(t)\), counting weakly order-preserving maps to \(\{1,\ldots,t\}\). If P has a chain of length \(r+1\), order-polynomial reciprocity gives
$$
\Omega_P(-r)=(-1)^{|P|}\overline\Omega_P(r)=0,
$$
because no strictly order-preserving map on a chain of \(r+1\) points can use only r values. The same root is established directly in the Lean proof below, without invoking reciprocity as an external assumption.

Suppose a nonzero polynomial \(Q\) has such an expansion with shifts in \(\{0,\ldots,L\}\) and all summands of the same degree N. At \(t=-L-1\), each factor \(t+i\) is strictly negative; hence every product has the same nonzero sign \((-1)^N\). The list of products is nonempty because Q is nonzero. Therefore
$$
(-1)^N Q(-L-1)>0.
$$
So Q cannot have a root at \(-L-1\). In particular, for a poset containing a chain of length \(L+2\), the same-degree shift representation is impossible for \(Q=N!\Omega_P\). This gives the necessary condition \(L\geq\operatorname{height}(P)-1\).

## Straight squares and a concrete witness

For the \(d\times d\) square, a chain along the top row and down the last column contains \(2d-1\) cells. Thus \(\Omega_P(-L-1)=0\) whenever \(L+2\leq2d-1\). For d≥3 the hypothesized L=d meets that inequality, and the conditions \(\lambda_1=\ell(\lambda)=d\) hold. Hence every such square contradicts the literal conjecture.

The smallest obstruction in this family is \(\lambda=(3,3,3)\). Its order polynomial is
$$
9!\Omega_P(t)=42t(t+1)^2(t+2)^3(t+3)^2(t+4).
$$
This follows from the classical MacMahon formula and is included here solely as a familiar cross-check; the Lean proof does not assume it. The polynomial vanishes at −4, whereas every degree-nine product with shifts 0,1,2,3 is negative there.

## Direct formal proof of the negative root

For each finite subset U of a partially ordered type, denote by p_U the polynomial of actual weak order-map counts on the induced poset. Splitting a map according to its values below a prescribed threshold yields the order-ideal coproduct. In particular, for nonnegative integer t,
$$
p_U(t+1)=\sum_{I\text{ ideal in }U}p_I(t).
$$
Both sides are polynomials and agree at infinitely many points, so this holds as an identity for rational t. The Lean development proves existence of p_U by induction on |U| and finite summation of polynomials.

Write M(U) for the maximal elements of U. For A⊆M(U), U∖A is an ideal of U. An ideal of U∖A is precisely an ideal I of U disjoint from A. Substitute the polynomial shift identity in the following expression:
$$
\begin{aligned}
\sum_{A\subseteq M(U)}(-1)^{|A|}p_{U\setminus A}(x)
 &=\sum_{I\text{ ideal in }U}
     p_I(x-1)\sum_{A\subseteq M(U)\setminus I}(-1)^{|A|}\\
 &=p_U(x-1).
\end{aligned}
$$
The innermost alternating sum is zero unless M(U)⊆I. Every element of a finite poset lies below a maximal element, so an ideal containing all maximal elements equals U. This proves the identity with no use of reciprocity.

Now induct on r. For r=0 a chain of length one means U is nonempty, and p_U(0)=0. If U has a chain of length r+2, then deleting any subset of maximal elements leaves its first r+1 points untouched. Apply the induction hypothesis at -r to each summand in the maximal-element identity with x=-r. It yields p_U(-r-1)=0.

This proves the general chain-root obstruction with the actual order-polynomial semantics. The finite grid gives the square witnesses via an explicit strict monotone chain. The source's weakly decreasing adjacent row/column convention is recovered by the explicit reversal bijection `Fin.rev`; the coordinatewise relation equals the transitive closure of those adjacent comparisons since the rectangle between any two comparable cells lies entirely in the skew diagram.

## Provenance and limits

The published Wiley text (first publication 20 August 2026, funding correction 25 August) and arXiv v3 give the same shift bound. A source search as of 2 December 2026 found no correction of this bound or explicit prior statement of this obstruction. Classical reciprocity and MacMahon already supply the ingredients. In particular the likely issue is the shift bound, not a deep failure of the hoped-for product expansion. The straight Fomin–Kirillov–Macdonald formula itself uses generator indices that can reach \(\lambda_1+\ell(\lambda)-1\), so shifts may reach \(\lambda_1+\ell(\lambda)-2\). The corrected wider-bound skew problem remains open here.

The [Marberg–Morales–Yu preprint](https://arxiv.org/abs/2611.19371), Theorem 6.14, states the classical straight Fomin–Kirillov formula and proves a shifted analogue; it does not repair the printed bound of Conjecture 6.9. Davis's cylindric result concerns Conjecture 7.9, not this shift bound. No claim of exclusive priority or human review is made.

## Verification

`Solution.lean` selects:
- `FKM.conjecture_6_9_false`;
- `FKM.square_counterexamples`.

Supporting `FKM.negative_root_of_chain` (in FKMRoot.lean), `FKM.no_fkm_of_root`, and `FKM.square_obstruction` establish the general proof, while `FKMFidelity.lean` verifies source-model equivalence. All support modules and solution compile with warnings treated as errors. Challenge is a separate statement-only module with exactly the two intended placeholders. The verified theorem has only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
