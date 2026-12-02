# Saaltink's q-Rado conjecture

**Source:** Mark Saaltink, *A theory of q-transversals*, arXiv:2503.12201v1, §4,
Conjecture 1, immediately after Theorem 18:
https://arxiv.org/html/2503.12201v1#S4
The author's June 2, 2025 Matroid Union article states the same conjecture:
https://matroidunion.org/?p=5844

## Theorem

Let $V$ be a finite-dimensional vector space over a field $F$, let $r$
be a q-matroid rank function on its subspace lattice, and let
$(X_i)_{i\in I}$ be any finite indexed family of subspaces. Set $k=|I|$,
$X(J)=\bigcap_{j\in J}X_j$, with $X(\emptyset)=V$, and let
$\bar n(X)=\min_{B\text{ a q-matroid basis}}\dim(B\cap X)$.
Then there exists a q-transversal of this family that is independent in
the q-matroid if and only if
$$
  \bar n(X(J))+|J|\leq \bar n(V)\quad\text{for every }J\subseteq I.
$$
This is the full source conjecture, even without finiteness of the field.
Here a q-transversal means a subspace of dimension $k$ for which every
vector basis admits a bijection from $I$ assigning a basis vector outside
$X_i$ to each $i$.

The key structural fact is that bar-nullity depends only on total rank:
$$
\bar n(X)=\max(0,r(V)+\dim X-\dim V).
$$
In fact any two q-matroids on the same finite-dimensional vector space
have a common independent subspace of every dimension up to the lesser
of their two ranks.

## 1. Common independent subspaces

For a q-matroid rank $r$, monotonicity, submodularity, and the dimension
bound imply
$$
r(B)-r(A)\leq \dim B-\dim A\quad(A\subseteq B).
$$
Indeed choose a complement $D$ to $A$; then $B=A+(B\cap D)$,
the summands intersect trivially, and submodularity bounds the increase
by $r(B\cap D)\leq\dim(B\cap D)$.

For any independent $A$, choose a maximal-dimensional $C\supseteq A$
with $r(C)=r(A)$. Every line $L\not\subseteq C$ increases rank
on $C$ by one, since otherwise $C+L$ is a larger rank-preserving
subspace. If $\dim A<r(V)$, then $C\ne V$. Submodularity on $C$
and $A+L$ now implies $r(A+L)=\dim A+1$: their sum is $C+L$
and their intersection contains $A$. Thus $A+L$ is independent
whenever $L\not\subseteq C$.

Two proper subspaces $C,D$ never cover a vector space. Pick $x\notin C$
and $y\notin D$; either one is already outside both, or $x+y$ is.
Consequently two q-matroids can extend a common independent space
simultaneously whenever it is below both ranks. Starting at zero proves
the common-independent theorem. The same argument for two equal rank
functions extends any independent subspace to a q-matroid basis.

## 2. The bar-nullity formula

Write $n=\dim V$, $r_0=r(V)$, $d=\dim X$.
On the same lattice, the function $s(A)=\dim A-\dim(A\cap X)$
is a q-matroid rank function: it is the dimension of the image in the
quotient $V/X$; the rank axioms follow from the modular dimension formula.
It has total rank $n-d$. By the common-independent theorem there is
a common independent $A$ of dimension $m=\min(r_0,n-d)$.
Independence for $s$ means $A\cap X=0$. Extend $A$ to an $r$-basis $B$.
Then $A+(B\cap X)\subseteq B$ is a direct sum, so
\(\dim$B\cap X$\leq r_0-m=\max(0,r_0+d-n)\).
For every basis (B'), modularity gives
\(\dim$B'\cap X$\geq r_0+d-n\)
and dimensions are nonnegative. The minimum is attained at $B$, proving
the formula, with no assumption of representability.

In particular $\bar n(V)=r_0$. The source inequalities are therefore
equivalent to
$$
 k\leq r_0,\qquad \dim X(J)+|J|\leq n\quad(J\subseteq I).
$$
For the forward direction, use $J=I$ to get $k\leq r_0$;
for each $J$ the inequality for the nonnegative maximum bounds
$r_0+\dim X(J)-n+|J|$ by $r_0$.
For the reverse direction use both inequalities and $|J|\leq k$.

## 3. A direct greedy q-Hall construction

We give a self-contained proof rather than treating the source's
q-transversal matroid theorem as an external premise. Call $T$ admissible
if $dim(T\cap X(J))+|J|\leq k$ for all $J$.
The zero space is admissible and independent. Suppose an independent
admissible $T$ has dimension (t<k). Call $J$ tight if equality holds.

Tight index sets are closed under intersection: put $A=T\cap X(J)$ and
$D=T\cap X(K)$. Their intersection is $T\cap X(J\cup K)$, whereas
their sum lies inside $T\cap X(J\cap K)$. By modularity of dimensions,
modularity of set cardinalities, and the two admissibility bounds,
$$
2k=\dim A+|J|+\dim D+|K|
\leq \dim(T\cap X(J\cap K))+|J\cap K|
    +\dim(T\cap X(J\cup K))+|J\cup K|\leq 2k.
$$
Thus both bounds are equalities. If there are any tight sets, the one
$J_0$ of least cardinality is included in every other tight set.
As (X$J$) is antitone in $J$, every tight $J$ then satisfies
$T+X(J)\subseteq P:=T+X(J_0)$. By the global Hall inequality and
tightness,
$$
\dim P=t+\dim X(J_0)-\dim(T\cap X(J_0))
\leq t+n-|J_0|-(k-|J_0|)=n+t-k<n.
$$
So $P$ is proper. If there are no tight sets, take $P=T$, also proper.

Since $t<k\leq r_0$, the subspace $C$ from the rank-extension argument
in §1 is proper. Choose $v\notin P\cup C$. Then $T'=T+Fv$ is independent
and has dimension (t+1). For any non-tight $J$, the intersection with
(X$J$) can grow by at most one and the original integral slack is at
least one. For tight $J$, $v\notin T+X(J)$, so the intersection dimension
does not grow at all (apply modularity to (T+X$J$) before and after
adjoining the line $Fv$). Thus (T') is admissible. Induct to dimension
$k$. This simultaneous construction works for every field.

## 4. Literal every-basis avoidance

For a $k$-dimensional $T$, the admissibility condition is equivalent
to the literal source q-transversal condition. For each basis
$b_1,\ldots,b_k$, form the bipartite graph from slots $i\in I$ to basis
indices $j$ with $b_j\notin X_i$. The neighbor set of $J$ consists
of precisely the basis vectors outside (X$J$). At most
$\dim(T\cap X(J))$ basis vectors lie inside the intersection, so
admissibility supplies Hall's condition. Hall's marriage theorem gives
the injective matching, hence a bijection since both sides contain $k$
elements.

Conversely for each $J$ extend a vector basis of $T\cap X(J)$ to one
of $T$. An avoiding matching for that adapted basis requires at least
(|J|) vectors outside the intersection. Since the inside vectors are
exactly a basis of the intersection, this is admissibility.

The preceding greedy construction establishes sufficiency. Necessity:
an independent q-transversal has dimension $k\leq r_0$, and admissibility
together with
$\dim(T\cap X(J))\geq k+\dim X(J)-n$ implies the global Hall inequalities.
Use §2 to recover the original bar-nullity inequalities. This proves both
directions of the exact conjecture.

## Formal verification and fidelity

The selected declaration is `QMatroidConnectivity.saaltink_qrado`.
The source-facing Lean `QRank` is exactly the three rank axioms;
`QBasis` describes independent subspaces of full rank; `barNullity`
is the natural-number infimum of actual basis intersection dimensions,
not an assumed alternative formula. `QTransversal` quantifies over
all bases indexed by `Fin (Fintype.card I)` and an injective matching;
on equal finite sets this is equivalent to the source's bijection.
All subspaces are actual Mathlib submodules. `Nat` difference is
truncated at zero, as required for the formula. All proofs use the
three standard axioms, no additional premises. The source's Theorems
15, 17 and 18 are credited; the proof uses no unformalized reliance
on those results. Ordinary Hall's marriage theorem is Mathlib's checked
finite version.

## Prior work

Search completed December 2, 2026: exact title and author, q-Rado and
q-transversal conjecture, bar-nullity, common independent subspaces of
q-matroids, arXiv revisions, Matroid Union, Project Diderot, Hexagon,
Palomar, and formal-mathematics search. The November 2025 Matroid Union
follow-up settles the separate minimal-presentation conjecture (Conj.2).
The trureturing report on Conj.3 proves q-transversal representability
and explicitly lists source Conj.1 as open:
https://the-omega-institute.github.io/trureturing-mdbook/Problems/saaltink-2025-q-transversal-representability.html
No previous resolution of the exact Conj.1 was located. Search
completeness is not guaranteed. No human peer review or author
endorsement is claimed. Jaime Nistal directed the project; AI assistance
derived and formally checked this proof.
