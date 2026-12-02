# Join and meet behavior of flag and complete building sets

**Jaime Nistal, with Codex/AI assistance.**

## Source and answer

Coron, Ferroni and Li, *Matroid analogues of Gal's conjecture*,
[arXiv:2604.04550v3, Section 9.2, Question 9.4](https://arxiv.org/html/2604.04550v3#S9.SS2),
ask how the subposets of flag and complete building sets on a matroid
fit into the lattice of all building sets, in particular whether either is a sublattice.

We prove that:

1. **Flag building sets form an ambient join-subsemilattice on any finite
   lattice**, hence in particular on every finite geometric lattice.
2. The flag subposet need not be closed under ambient meets, even on the
   Boolean matroid of rank three.
3. The complete subposet need not be closed under either ambient meets or
   ambient joins, on Boolean matroids of ranks three and four respectively.
4. In fact the complete subposet need not have an intrinsic join even
   when a pair has upper bounds.

Thus neither subposet is always a sublattice. The positive universal
join-closure statement is stronger than a mere counterexample to the
sublattice question. We do not claim that the flag subposet never has
intrinsic meets, or resolve the follow-up question about all possible
additional convex-geometry structures.

## 1. Building-set factorization

Let $L$ be a finite lattice with bottom $0$. For a collection $G$ of
nonzero elements and $x\in L$, let $F_G(x)$ be the set of maximal elements
of $G$ below $x$. A building set is a collection for which the canonical
join map

$$\prod_{f\in F_G(x)}[0,f]\longrightarrow [0,x],\qquad
          (z_f)_f\longmapsto\bigvee_f z_f$$

is a poset isomorphism for each $x$. This is the source's Definition 2.1.
Its inverse sends $z\le x$ to $(z\wedge f)_f$. In particular,

$$
 z=\bigvee_{f\in F_G(x)}(z\wedge f),\qquad
 \left(\bigvee_{f\in F_G(x)} p_f\right)\wedge f=p_f
 \quad(0\le p_f\le f).
 \tag{1}
$$

The formalization uses these mutually inverse identities, and proves their
equivalence to the canonical product-of-intervals order isomorphism in
Iso.lean (including equivalence of the zero-padded coordinate
representation with the dependent product of actual factor intervals).
Distinct factors have meet zero. Every element of $G$ below $x$ lies below
a factor, by finiteness.

Two elementary consequences will be used.

**Overlap closure.** If $u,v\in G$ and $u\wedge v\ne0$, then $u\vee v\in G$.
Otherwise place $u,v$ below factors of $u\vee v$. They must be distinct
factors (if the same factor contained both, that factor would equal the
join), so $u\wedge v=0$, a contradiction.

**Extension lemma.** If $H\supseteq G$, $0\notin H$, and $H$ is
overlap-closed, then $H$ is a building set.

Here is a direct proof of the extension lemma, included in the formalization.
For fixed $x$, write $T=F_G(x)$ and $S=F_H(x)$. Distinct elements of $S$
have meet zero by overlap closure and maximality. Each $t\in T$ lies below
some $s\in S$. For $z\le x$, (1) for $T$ proves
$z=\bigvee_{s\in S}(z\wedge s)$.

For the other identity, take arbitrary $p_s\le s$ and write
$z=(\bigvee_s p_s)\wedge s_0$. To prove $z\le p_{s_0}$, check
each $T$ coordinate of $z$. If $t\le s\ne s_0$, the coordinate is zero,
because $s\wedge s_0=0$. If $t\le s_0$, the coordinate is at most
$(\bigvee_s p_s)\wedge t$. In the product decomposition for $T$,
projection onto $t$ preserves joins. All summands other than
$p_{s_0}\wedge t$ have zero projection, so the coordinate is at most
$p_{s_0}$. Joining all $T$ coordinates proves the desired upper bound.
The opposite inequality $p_{s_0}\le z$ is immediate.
Thus (1) also holds for $S$.

The ambient join of two building sets $G,H$ is therefore the intersection
of all building-set upper bounds: this family is nonempty because
the collection of all nonzero lattice elements is one such upper bound;
the intersection contains $G$, omits zero, and is overlap-closed, so
the extension lemma proves it is a building set. It is the ambient least
upper bound by construction. This recovers the needed join existence
from the earlier general result of
[Backman–Danner, *Convex Geometry of Building Sets*, arXiv:2403.05514v2](https://arxiv.org/html/2403.05514v2),
in particular their Proposition 2.2 and subsequent lattice results.
Their characterization and lattice theorem are not claimed as new.

## 2. Flag building sets are closed under ambient joins

We use the source's equivalent flag criterion (Lemma 3.15): if an
antichain $S\subseteq G$, $|S|\ge2$, has its join in $G$, some two distinct
members of $S$ have their join in $G$. The precise equivalence with the
nested-set complex being flag is also formally verified in FlagIso.lean.

First, suppose $G$ is a flag building set and $T$ is an antichain
of members of $G$ such that no pair has join in $G$. Then

$$F_G\left(\bigvee T\right)=T. \tag{2}$$

To prove (2), write $x=\bigvee T$. Each $t\in T$ lies under some
factor of $x$. Distinct factors have meet zero. For every factor $f$,
the coordinate projection onto $f$ preserves joins by (1), so

$$f=x\wedge f=\bigvee_{t\in T:t\le f} t.$$

The subfamily on the right cannot be empty since $f$ is nonzero. It
cannot contain two or more members: its join $f$ is in $G$, so flagness
would yield a pair with join in $G$, contrary to hypothesis.
Therefore $f$ is a member of $T$. Every $t\in T$ is under one of
these factors, and antichainness forces equality with that factor.
This proves (2).

Now let $J$ be the ambient join of two flag building sets $G,H$ and
suppose for contradiction that $J$ is not flag. There is an antichain
$S\subseteq J$, $|S|\ge 2$, with $x=\bigvee S\in J$, but such that
$s\vee t\notin J$ for every distinct $s,t\in S$.

By overlap closure of $J$, distinct $s,t\in S$ have zero meet.
Consider the union $T_G=\bigcup_{s\in S} F_G(s)$ of their factor sets in
$G$. It is an antichain in $G$. Indeed, factors within a given $s$ are
incomparable by maximality, and distinct nonzero factors from different
members of $S$ cannot be comparable because the latter meet in zero.

No pair in $T_G$ has join in $G$. For factors from the same $s$ this
follows from maximality. For factors $u\le s$, $v\le t$ from distinct
$s,t$, suppose $u\vee v\in G\subseteq J$. Since $u,v$ are nonzero,
overlap closure of $J$ applied first to $s$ and $u\vee v$, then to their
join and $t$, implies $s\vee t\in J$, a contradiction.

The join of $T_G$ is $x$, by the factor identities at each $s$.
Thus (2) gives $F_G(x)=T_G$. In particular every element of $G$ below
$x$ lies under some member of $S$. The same argument holds for $H$.

Define

$$
 K=\{y\in L:y\ne0,\quad y\le x\ \Longrightarrow\
                             \exists s\in S\ (y\le s)\}.
$$

We have $G,H\subseteq K$. Also $K$ is overlap-closed: consider $a,b\in K$
with nonzero meet. Their join is nonzero. If $a\vee b\le x$, then
$a\le s$, $b\le t$ for some $s,t\in S$. The nonzero meet forces $s=t$
because distinct members of $S$ meet in zero. Hence $a\vee b\le s$ and
the join belongs to $K$. If $a\vee b\not\le x$, membership is automatic.

By the extension lemma, $K$ is a building set, since it contains $G$,
omits zero and is overlap-closed. The ambient least-upper-bound property
of $J$ gives $J\subseteq K$. But $x\notin K$: if $x\le s\in S$, all
members of $S$ would be below $s$, impossible for an antichain of size
at least two. This contradicts $x\in J$.

Therefore $J$ is flag. The proof did not require geometricity, only
finiteness of the lattice.

## 3. Neither class is always closed under ambient meets

For these counterexamples use the Boolean lattice on $\{1,2,3\}$, i.e.
the lattice of flats of the Boolean matroid $U_{3,3}$. A building set
contains the singletons and is closed under unions of intersecting sets.
This characterization in the Boolean case is classical; the formalization
proves directly that the singleton building set satisfies (1), then
uses the extension lemma for the explicit families.

Let

$$
 G=\{1,2,3,12,123\},\qquad H=\{1,2,3,23,123\}.
$$

Here a string of digits denotes the subset of those elements.
Both are flag. For instance, in $G$ any antichain with join in $G$
using at least two members either already consists of two members,
or is the three singletons, and then the pair $1,2$ has join $12\in G$.
The analogous argument works for $H$ with pair $2,3$.

Their ambient meet is the intersection

$$G\cap H=\{1,2,3,123\},$$

itself a building set. This intersection is not flag: the three
singletons join to $123$ but no two have their join present.

The same example also witnesses failure of ambient meet closure for
complete building sets. In the Boolean lattice, completeness means that
there is a total order such that every nonempty initial segment, in that
order, of every building member is itself a building member (source
Example 3.7). The formalization proves the equivalence of this description
to the full Definition 3.1 in the Boolean case, including arbitrary
intervals $[F,S]$, in CompleteIso.lean.

$G$ is complete for $1<2<3$, and $H$ is complete for $3<2<1$.
Their intersection is not complete for any total order because the
three-element member has no two-element subset in the building set.

## 4. Complete building sets are not ambient join-closed

On the Boolean matroid $U_{4,4}$ let

$$
 G=\{1,2,3,4,12,123\},\qquad
 H=\{1,2,3,4,34,134\}.
$$

Both are complete: use respectively $1<2<3<4$ and $4<3<2<1$.
Their ambient join is

$$J=\{1,2,3,4,12,34,123,134,1234\}.$$

Indeed, $123$ and $134$ intersect nontrivially, forcing their union
$1234$. The displayed family contains the union of the two starting
families, is overlap-closed, and no other member is needed. Hence it is
the least building-set upper bound.

But $J$ is not complete for any order. The only pair contained in $123$
that belongs to $J$ is $12$, so any completeness order must have $1<3$.
The only pair contained in $134$ belonging to $J$ is $34$, so such an
order must have $3<1$. This is impossible.

## 5. The complete subposet can lack even an intrinsic join

For the same $G,H,J$ as in Section 4, consider the two larger building sets

$$
 K_1=J\cup\{13\},\qquad
 K_2=J\cup\{14,124\}.
$$

Both are complete: respectively for $1<3<2<4$ and $1<2<4<3$.
They are overlap-closed and contain both $G,H$.

If the complete-building-set subposet had a least upper bound $A$ for
$G,H$, it would have to be contained in both $K_1,K_2$. Their intersection
is $J$, so $A\subseteq J$. The ambient join property gives $J\subseteq A$,
which forces $A=J$, impossible because $J$ is not complete.
Thus some pairs in the complete subposet have upper bounds but no
intrinsic least upper bound.

This last point is stronger than failure of preservation of an ambient
join. By contrast, the flag subposet always possesses intrinsic joins
by Section 2; its ambient meet obstruction should not be interpreted
as a general failure of intrinsic meets.

## Verification and attribution

The finite counterexamples are verified by Lean's kernel-reduced decisions,
not external/native axioms. The universal join theorem is a symbolic proof
for arbitrary finite lattices. All selected theorem axioms are exactly
propext, Classical.choice, Quot.sound. All statements have matching
standalone Challenge declarations.

The work attributes source definitions and Question 9.4 to Basile Coron,
Luis Ferroni and Shiyue Li, and the earlier characterization and
lattice/convex-geometry results to Spencer Backman and Rick Danner.
Targeted searches for the precise sublattice question and general
flag-building-set join closure found no previous resolution as of
2026-12-02. We claim the described new structural answer, not the known
theorems on building-set lattices or the unrelated conjectures about
Chow rings, real-rootedness, or gamma positivity. No human peer review
or original-author endorsement is claimed.
