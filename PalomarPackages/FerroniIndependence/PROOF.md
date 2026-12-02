# A rank-two matroid whose independence-polytope Ehrhart numerator has nonreal roots

**Jaime Nistal, with Codex/AI assistance.**
**Source:** Luis Ferroni Rivetti, *The Ehrhart Theory of Matroid Polytopes*, doctoral thesis, University of Bologna (2022), Conjecture 5.1.2, p. 80 ([PDF, p. 94](https://amsdottorato.unibo.it/id/eprint/9945/1/FerroniRivetti_Luis_tesi.pdf#page=94)).

## Scope and attribution

The thesis conjecture asks for real-rootedness of the Ehrhart $h^*$-polynomial of both the basis polytope and the independence polytope of every matroid. Houshan Fu, *Real-rootedness and ultra log-concavity of rank-two matroid Ehrhart $h^*$-polynomials*, [arXiv:2609.37439v2](https://arxiv.org/html/2609.37439v2), Theorem 1.1 and Section 4, already disproves the **base-polytope** assertion, using a rank-two matroid with parallel-class sizes $(4,561,600)$ and a scaled reciprocal Laguerre inequality certificate. We credit that work and adapt its choice of parameters and evaluation point. We do not claim to be the first to disprove the conjunction or the already-refuted base-polytope clause.

Here we prove the separate **independence-polytope** assertion false for a rank-two matroid with parallel classes $(3,561,600)$. This is an explicit counterexample on 1164 elements. The degree of its $h^*$-polynomial is 564. The full certificate uses integer arithmetic rather than approximate root location. A source search on December 2, 2026 found Fu's base-polytope result but no earlier disproof of this separate independence-polytope assertion; independent human evaluation is welcome.

## 1. The matroid and actual polytope

Partition the ground set into three classes of sizes $a,b,c$. Declare a set independent if it has at most two elements and has no two in the same class. This is the rank-two truncation of a partition matroid. Indeed, the empty set is independent, subsets of independent sets are independent, and a larger independent set has a represented class missing from a smaller independent set, giving the exchange element. The rank of a subset $S$ is
$$r(S)=\min(2,\#\{\text{classes meeting }S\}).$$
The standard rank-inequality description of the independence polytope is $I(M)=\{x\ge0:x(S)\le r(S)\text{ for every }S\}$. For this matroid it is equivalent to the three class-sum bounds $x(C_i)\le1$, together with the total-sum bound $x(E)\le2$. Thus for an integer $q\ge0$, the lattice points of $qI(M)$ are exactly the nonnegative integer vectors satisfying these same inequalities with right sides $q,q,q,2q$.

In Lean, `rankTwoMatroid` is an actual Mathlib `Matroid`, constructed from the finite independent-set axioms. The maximum-cardinality characterization of rank and the equivalence of all rank inequalities with the class-sum inequalities are proved in `MatroidBridge.lean`. The public `MatroidLattice` definition in `Solution.lean` expresses rank inequalities by witnessing an independent subset of the required cardinality; it does not merely assign a proposed sequence to a polynomial.

## 2. Counting every dilate

Set $n=a+b+c$ and $m=n+1$. Adding one nonnegative slack coordinate makes the total sum exactly $2q$. Unrestricted weak compositions of $2q$ into $m$ parts number $\binom{2q+m-1}{m-1}$. Two different classes cannot both have sum exceeding $q$. Therefore
$$L(q)=|qI(M)\cap\mathbb Z^n|=\binom{2q+m-1}{m-1}-V_a(q)-V_b(q)-V_c(q),$$
where $V_s(q)$ counts weak compositions with the first $s$ parts summing to more than $q$.

Move one coordinate from the complement into the constrained class. The new violations have the previous class sum at most $q$ and the remaining complement sum at most $q-1$; conversely these two bounded vectors determine the moved coordinate by the total sum. Stars and bars therefore gives
$$ V_{s+1}(q)-V_s(q)=\binom{q+s}{s}\binom{q+m-s-2}{m-s-1}.$$
For $q=0$ there are no violations, and the right side is zero for all relevant $s$.

This is proved by explicit finite-type equivalences and cardinal arithmetic in `LatticeCounts.lean` and `ActualCount.lean`, for every $q$.

## 3. The exact Ehrhart numerator

Write $K_D(q,j)=\binom{q+D-j}{D}$, interpreted as zero when $q<j$ for $D>0$. These are the coefficients of $t^q$ in $t^j/(1-t)^{D+1}$.

The unrestricted weak composition count has numerator
$$\sum_j\binom{m}{2j}t^j$$
over denominator $(1-t)^m$: separate every coordinate into twice a nonnegative integer plus its parity bit; the even total imposes $2j$ odd coordinates, after which the halved vector sums to $q-j$. Thus the coefficient identity follows for every $q$.

For each violation increment, the numerator over that denominator is
$$\sum_{j\ge1}\binom{s+1}{j}\binom{m-s-2}{j-1}t^j.$$
Here is a direct combinatorial justification. Put $A=s$ and $B=m-s-1$. The product $\binom{q+A}{A}\binom{q+B-1}{B}$ counts two weakly increasing lists of lengths $A,B$ with entries in $[0,q]$ and $[0,q-1]$, respectively. Merge in increasing order with the first list before the second in a tie. Each second-list run forces a strict increment at its end, including the end-bound when the merged list ends in a second-list entry. If there are $j$ such runs, their positive lengths can be chosen in $\binom{B-1}{j-1}$ ways and their distinct gaps amongst the $A$ first-list entries in $\binom{A+1}{j}$ ways. The remaining weak sequence count is $K_{A+B}(q,j)$. Summing proves the identity.

For the Lean proof, `Parity.lean` implements the first parity bijection. `EhrhartKernel.lean` proves the second identity by an all-parameter binomial induction; in particular
$$
(q+A+1)K_{A+B}(q,j+1)=
(j+A+2)K_{A+B+1}(q,j+1)+(B-j-1)K_{A+B+1}(q,j+2)
$$
for $0\le j<B$, and the corresponding coefficient recurrence is Pascal's identity. `Numerator.lean` combines the counts exactly.

Consequently, with $p_{s,m,0}=0$ and, for $j\ge1$,
$$p_{s,m,j}=\sum_{k=j}^{s}\binom{k}{j}\binom{m-k-1}{j-1},$$
we have
$$h_j=\binom{m}{2j}-p_{a,m,j}-p_{b,m,j}-p_{c,m,j}.$$
This also follows from Fu's base formula after adding a singleton parallel class: the independence polytope decomposes into the simplex of total sum at most one and a lattice-isomorphic base polytope with the singleton slack bounded by one, glued along the simplex facet of total sum one. Their Ehrhart numerator difference is $t$. The direct lattice counting proof above does not assume Fu's base formula.

For $(a,b,c)=(3,561,600)$ and $m=1165$, the binomial majority identity
$$p_{s,m,j}=\sum_{r=0}^{j-1}\binom{s+1}{2j-r}\binom{m-s-1}{r}$$
follows by changing $s$ by one and telescoping Pascal's identity. By Vandermonde, the complementary pair of majority sums together with the equality case partitions all $2j$-subsets. This yields
$$\begin{aligned}
h_j={}&\binom{564}{j}\binom{601}{j}
+\binom{563}{j}\binom{601}{j-1}
+\binom{562}{j}\binom{602}{j-1}
-p_{3,1165,j}.
\end{aligned}$$
As usual, a binomial coefficient with invalid lower index is zero. All terms vanish for $j>564$, while $h_{564}=\binom{601}{564}>0$. This simplification is proved in `CoeffIdentity.lean` from the exact coefficient formula, not substituted as an assumption.

## 4. An exact nonreal-root certificate

For a real polynomial $F$ that splits into real linear factors, the Laguerre inequality holds:
$$\mathcal L(F)(x)=F'(x)^2-F(x)F''(x)\ge0.$$
It follows directly from $\mathcal L(FG)=G^2\mathcal L(F)+F^2\mathcal L(G)$, since constants and linear factors satisfy the inequality.

Let $d=564$, $D=d^2=318096$ and define the integer polynomial
$$R(x)=\sum_{k=0}^d h_{d-k}D^{d-k}x^k=D^d h^*_{I(M)}{}^{\rm rev}(x/D).$$
Real-rootedness of $h^*_{I(M)}$ would imply that of $R$, by reversal and positive scaling. Starting with $(u,v,w)=(0,0,0)$, process the coefficients $h_{d-k}D^{d-k}$ for $k=d,d-1,\ldots,0$ by the simultaneous recurrence at $x=-481$:
$$ (u,v,w)\longleftarrow (h_{d-k}D^{d-k}+xu,\ u+xv,\ 2v+xw).$$
It gives exactly $(R(x),R'(x),R''(x))$. The certificate is the strict integer inequality
$$v^2<uw.$$
`Numeric.lean` checks this by kernel reduction with `decide`, not `native_decide`. Its fast binomial recursion is proved equal to `Nat.choose`. `Witness.lean` proves that the Horner triple evaluates the polynomial and derivatives as claimed, and identifies that polynomial with the scaled reciprocal of the actual explicit numerator. For intuition but not as proof, normalizing the reciprocal by its positive constant term and substituting $-x/D$ gives, at $x=481$, approximate values $3.2378009649\cdot10^{-12}$, $-4.2712245797\cdot10^{-12}$, $1.1976704723\cdot10^{-11}$ for value and first two derivatives, and Laguerre difference about $-2.05348\cdot10^{-23}$.

Thus $R$ does not split over the reals, hence neither does the Ehrhart numerator. By the fundamental theorem of algebra there is a complex zero with nonzero imaginary part. The selected theorem `FerroniIndependence.ferroni_independence_counterexample` proves that conclusion together with the defining coefficient identity for **every** dilate of the actual matroid independence polytope. Uniqueness of the numerator is established through the unit lower triangular matrix $K_D(q,j)$, and `ferroni_independence_all_numerators` shows that every polynomial satisfying that identity has a genuinely nonreal root.

## Verification and limitations

All solution modules are Lean 4.36.0 with pinned Mathlib; there are no admissions in the solution and the selected theorems use only `propext`, `Classical.choice`, and `Quot.sound`. No human referee report or source-author endorsement is claimed. This is a complete negative answer to the independence-polytope clause, not a resolution of the separate unimodality assertion, nor a novelty claim concerning Fu's earlier base-polytope disproof.

### Standalone challenge interface (v3)
The protected Challenge imports only Mathlib and states existence of an actual
Mathlib matroid satisfying the explicit independent-set condition and its
nonreal Ehrhart-numerator root. Its second theorem asserts nonreal roots of
every numerator of every matroid satisfying that same condition. Existence
is witnessed by the original constructed matroid; the all-numerators result
uses the original exact counting argument for arbitrary such matroids. Thus
the source-facing types depend on predicates, not a module-local matroid
construction with proof fields. No mathematical certificate is weakened.
