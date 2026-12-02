# The Schrijver–Seymour weight-sum conjecture for representable matroids

**Result.** Let $M$ be a finite matroid represented over a field $K$, let $G$ be an abelian group, and let $w:E(M)\to G$ assign weights to elements. Put
$$
S=\{\sum_{e\in B} w(e): B\text{ a base of }M\},\qquad H=\{h\in G:h+S=S\}.
$$
If either $K$ has characteristic zero (with no restriction on $G$), or $G$ is finite and its order is nonzero in $K$, then
$$
|S|\ge |H|\left(1-r(M)+\sum_{Q\in G/H}r_M(w^{-1}(Q))\right).
$$

This proves Schrijver and Seymour's Conjecture 4.2 for arbitrary abelian groups and all characteristic-zero representable matroids, and for finite groups in every compatible representation characteristic (1990, p. 288), in its equivalent stabilizer formulation used in [Open Problem Garden OPG-369](https://www.openproblemgarden.org/op/bases_of_many_weights). In particular it applies to every abelian group when the matroid is representable in characteristic zero, including all graphic and regular matroids. It also applies to suitable positive-characteristic representations, provided the characteristic does not divide $|G|$. **It does not resolve the unrestricted conjecture for arbitrary matroids.**

The two selected theorems in Lean are `DeterminantalKneser.schrijver_seymour_representable` (finite group, compatible characteristic) and `DeterminantalKneser.schrijver_seymour_representable_any_group` (arbitrary group, characteristic zero). The formalization uses actual Mathlib matroids, actual independent sets and bases, and Mathlib's rank function, not a surrogate rank oracle. The matrix representation is the usual one: a subset is independent precisely when its indexed columns (or equivalently rows with the transposed convention) are linearly independent. A full-row-rank representation may always be chosen. The proof covers rank zero separately. Every mathematical step below, including the existence of the Fourier basis and the reduction to algebraic closure, is machine checked.

## 1. A determinantal dimension theorem

Let $K$ be an infinite field, $I$ a finite nonempty coordinate set, and $V$ a finite-dimensional $K$-vector space. For every $i\in I$ let $F_i:V\twoheadrightarrow K^r$ be a surjective linear map, $r\ge1$. Set
$$
J=(F_i)_{i\in I}:V\to (K^r)^I,
\quad
D=\operatorname{span}_K\{(\det(F_i v_1,\ldots,F_i v_r))_{i\in I}:v_1,\ldots,v_r\in V\}\subseteq K^I.
$$
For $A\subseteq I$, let $P_A$ be coordinate clipping: retain coordinates in $A$, replace the rest by zero. Suppose **no nonempty proper** $A\subset I$ satisfies $P_A D\subseteq D$. Then
$$
\dim\operatorname{im}J\le\dim D+r-1. \tag{1}
$$

### Genericity and the pencil lemma

The claim is immediate for $r=1$, when $D=\operatorname{im}J$. For $r\ge2$ we choose a pivot $u\in V$ with every distinguished first coordinate $F_i(u)_0\ne0$, and such that the space
$$
D_u=\operatorname{span}\{(\det(F_i u,F_i v_2,\ldots,F_i v_r))_i\}
$$
still admits no nontrivial clipping.

Such pivots form the complement of finitely many proper linear subspaces. Indeed, each pivot coordinate is a nonzero linear functional since $F_i$ is surjective. For each nontrivial $A$, since $D$ is not clipping-invariant, some generating determinant vector has its clip outside $D$, say the generator from a tuple $(v_1,\ldots,v_r)$. Holding $v_2,\ldots,v_r$ fixed, the preimage of $D$ under the linear map
$$
x\mapsto P_A(\det(F_i x,F_i v_2,\ldots,F_i v_r))_i
$$
is a proper subspace (it does not contain $v_1$). A pivot avoiding it provides a witness that $D_u$ is not clipping-invariant, because $D_u\subseteq D$. There are only finitely many $A$. Over an infinite field a finite union of proper subspaces cannot cover $V$: inductively choose a point avoiding earlier subspaces, and vary along a line in a direction outside the new subspace; each earlier bad subspace meets the line in at most one point. We call such pivots admissible.

For an admissible pivot define the linear map
$$
L_u(v)_{i,j}=F_i(u)_0 F_i(v)_j-F_i(v)_0 F_i(u)_j,\qquad 1\le j<r.
$$
Choose $u$ admissible with maximum rank of $L_u$; there is a maximum since ranks are bounded integers. For every $v\in V$, $u+t v$ is admissible for all but finitely many $t\in K$. Since $L_{u+t v}=L_u+tL_v$, the following elementary pencil lemma applies:

**Pencil lemma.** If $A,B$ are linear maps and $\operatorname{rank}(A+tB)\le\operatorname{rank}A$ for all but finitely many $t$, then $B(\ker A)\subseteq\operatorname{im}A$.

For otherwise choose $k\in\ker A$ with $Bk\notin\operatorname{im}A$, and $x_1,\ldots,x_m$ whose $A$-images form a basis of the range $(m=\operatorname{rank}A)$. The family
$$
Ax_1+tBx_1,\ldots,Ax_m+tBx_m,Bk
$$
is linearly independent at $t=0$. Compose with a fixed linear map taking this independent family at $0$ to standard coordinate vectors; the resulting square determinant is a polynomial in $t$ with nonzero constant term. Hence the family remains independent outside finitely many roots. For a nonzero such $t$, replace the last vector by $tBk=(A+tB)k$. All $m+1$ independent vectors now belong to the range of $A+tB$, contradiction. This proves the lemma, and specifically
$$
L_v(\ker L_u)\subseteq\operatorname{im}L_u.\tag{2}
$$

### Projecting the pivot away

For each coordinate set
$$
F'_i(v)_j=F_i(v)_j-\frac{F_i(v)_0}{F_i(u)_0}F_i(u)_j,
\qquad 1\le j<r.
$$
This is a surjective map $V\to K^{r-1}$, since $F_i$ is onto and the corresponding projection of $K^r$ is onto. We have $L_u(v)_i=F_i(u)_0F'_i(v)$. Subtracting $F_i(u)_j/F_i(u)_0$ times the first column from column $j$ of the determinant gives the exact identity
$$
\det(F_i u,F_i v_2,\ldots,F_i v_r)
=F_i(u)_0\det(F'_i v_2,\ldots,F'_i v_r).
$$
Thus $D_u$ is the coordinatewise nonzero dilation of $D'$, the determinant space for the maps $F'_i$. These spaces have the same dimension, and dilation commutes with every coordinate clip. Consequently $D'$ still has no nontrivial clipping and $\dim D'\le\dim D$.

Let $k\in\ker L_u$. For each $i$, all the pivot-pair minors vanish, so $F_i(k)=c_iF_i(u)$ for some $c_i\in K$. Equation (2) gives, for every $v$,
$$
-L_v(k)=\big(c_iL_u(v)_i\big)_i\in\operatorname{im}L_u.
$$
Hence for every $v$ one can choose $y\in V$ with $F'_i(y)=c_iF'_i(v)$ simultaneously for all $i$. By replacing the first argument of any generating determinant for $D'$ with this $y$, we see that multiplication by $c=(c_i)_i$ preserves $D'$.

If two values of $c_i$ differed, choose one value $a$. The polynomial
$$
p(X)=\prod_{j:c_j\ne a}\frac{X-c_j}{a-c_j}
$$
satisfies $p(c_i)=1$ when $c_i=a$, and $0$ otherwise. Since multiplication by $c$ preserves $D'$, so does multiplication by $p(c)$, a nontrivial coordinate clipping. Contradiction. All $c_i$ are therefore a common scalar $c$, giving $k-cu\in\ker J$. Since the kernel of $J'=(F'_i)_i$ is the kernel of $L_u$, this proves
$$
\ker J'\subseteq\ker J+Ku,
\qquad \operatorname{rank}J\le\operatorname{rank}J'+1.
$$
Apply induction to $J'$:
$$
\operatorname{rank}J\le\operatorname{rank}J'+1
\le\dim D'+(r-1)-1+1\le\dim D+r-1.
$$
This establishes (1). The Lean proof (`Pencil`, `Good`, `Projection`, `Cross`, `ScalarClip`, `Core`) is entirely elementary finite linear algebra.

## 2. Fourier basis over the appropriate field

Assume temporarily that $K$ is algebraically closed and $|G|\ne0$ in $K$. Let $I$ be the finite set of $K$-valued additive characters $\chi:G\to K^\times$, satisfying $\chi(g+h)=\chi(g)\chi(h)$. Define $b_g\in K^I$ by $b_g(\chi)=\chi(g)$. Then the $b_g$, $g\in G$, form a basis, with
$$
b_0=1,\qquad b_{g+h}=b_gb_h.
$$

For clarity, the existence of this basis is proved within Lean without assuming a character duality theorem. The translation maps $T_g(f)(x)=f(g+x)$ on $K^G$ commute. Every nonzero invariant subspace contains a minimal nonzero invariant subspace $W$ (minimize dimension). For each $g$, the restriction of $T_g$ to $W$ has an eigenvalue because the field is algebraically closed. Its nonzero eigenspace is invariant under all translations by commutativity, hence by minimality equals $W$. Thus any nonzero $f\in W$ is a common eigenvector. Its value $f(0)$ cannot be zero, since translating would then force every value zero. Dividing by $f(0)$ yields a character.

Let $C\subseteq K^G$ be the span of all characters. It is invariant under all translations. Choose any projection $P$ onto $C$ (a left inverse to inclusion, available for vector spaces). The average
$$
A=|G|^{-1}\sum_{g\in G}T_{-g}PT_g
$$
still maps into $C$, is the identity on $C$, and commutes with every translation (reindex the finite sum). If $C$ were proper, the kernel of $A$ would be a nonzero invariant subspace, containing a character by the preceding paragraph. That character would lie in both $C$ and $\ker A$, impossible. So the characters span $K^G$. Distinct characters are linearly independent by Dedekind's classical independence of monoid homomorphisms, already in Mathlib. Thus they form a basis, and there are $|G|$ of them.

The transposed evaluation functions $b_g$ are also independent: a relation $\sum_g a_g b_g=0$ says $\sum_g a_g\chi(g)=0$ for every character. Since the characters span all functions on $G$, the same relation holds on each coordinate delta function, implying every $a_g=0$. Cardinality gives the desired basis. This is formalized in `FourierExists` and `FourierDual`.

## 3. Aperiodic weighted bases

Let $v_e\in K^r$ be a full-rank representation of the matroid. Take $V=K^{E(M)}$ and, for $\chi\in I$, define
$$
F_\chi((x_e)_e)=\sum_e x_e\chi(w(e))v_e.
$$
Each $F_\chi$ is surjective since all the character values are nonzero and the vectors $v_e$ span $K^r$.

For each $g\in G$, let $V_g=\operatorname{span}\{v_e:w(e)=g\}$. Its dimension is $r_M(w^{-1}(g))$. The image of the joint map $J$ is the direct sum of the vectors $b_g\otimes V_g$, because the $b_g$ form the Fourier basis. Therefore
$$
\dim\operatorname{im}J=\sum_{g\in G}r_M(w^{-1}(g)).
$$
The determinant space $D$ is exactly the span of $b_s$ for $s\in S$. Indeed, taking the coordinate coefficient delta vectors corresponding to $r$ ground elements $e_1,\ldots,e_r$ produces
$$
\big(\det(v_{e_1},\ldots,v_{e_r})\chi(\sum_j w(e_j))\big)_\chi.
$$
The determinant is nonzero precisely for a basis, and multilinearity expresses every determinant vector as a linear combination of these. Thus $\dim D=|S|$.

If $S$ is aperiodic, we show that no nontrivial clipping preserves $D$. Any clipping $P_A$ is multiplication by the coordinate indicator $1_A$. Expand $1_A=\sum_g a_g b_g$ in the Fourier basis. If it maps $D$ into $D$, then for each $s\in S$,
$$
1_A b_s=\sum_g a_g b_{g+s}\in D.
$$
Independence of the Fourier basis implies $a_g\ne0\Rightarrow g+S\subseteq S$, hence $g+S=S$ since $S$ is finite. By aperiodicity $g=0$. Then $1_A=a_0b_0$ is constant, which is possible only for a trivial clipping. Apply (1) to obtain
$$
|S|\ge 1-r+\sum_{g\in G}r_M(w^{-1}(g)).
$$
This is the desired aperiodic case of Conjecture 4.2, with exact base and rank identities checked in `Labelled`, `LabelledRank`, `FourierSpace`, `Aperiodic`, and the actual Matroid bridge.

## 4. General stabilizer

For arbitrary $S$ let $H=\{h:h+S=S\}$, a subgroup. The quotient set $\bar S\subseteq G/H$ is aperiodic: a period in the quotient lifts to a period of $S$, since $S$ is already a union of $H$-cosets. Every occupied coset contains exactly $|H|$ points of $S$, so $|S|=|H||\bar S|$. The quotient weight map has inverse image of a point $Q$ equal to $w^{-1}(Q)$, and its base sums are exactly $\bar S$. Its group order remains nonzero in $K$ by Lagrange's theorem. Apply the aperiodic bound to this quotient and multiply by $|H|$, giving the stated inequality. The rank-zero case has only the empty base, so its sum set is $\{0\}$ and the bound is equality.

## 5. Removing algebraic closedness

Given a representation over any field $K$ with $|G|\ne0$ in $K$, extend its coefficients to an algebraic closure of $K$. Linear independence of finite vector families is unchanged by field extension (Mathlib's `linearIndependent_algebraMap_comp_iff`), so the actual matroid, its subset ranks, and all its bases are unchanged. The group order remains nonzero. The algebraically closed case therefore gives the same inequality for the original matroid. This final bridge is machine checked in `Solution.lean`.


## 6. Passing from finite to arbitrary abelian groups in characteristic zero

Even if the group $G$ is infinite, the finite ground set means that the
weights lie in the subgroup $A=⟨w(e): e∈E(M)⟩$. Restriction
from $G$ to $A$ does not change any of the quantities in the inequality.
In fact, $S≠∅$, so every period $h$ is a difference of two
points of $S$ and belongs to $A$. The nonempty inverse images of cosets
of this subgroup are also unchanged. This observation is formalized as
an instance of the general transfer lemma below.

**Finite separation lemma.** For every finite subset $T$ of an abelian
group $A$ generated by finitely many elements, there is a homomorphism
from $A$ to a finite abelian group that is injective on $T$.

Here is a proof using standard integral Smith normal form. The generators
give a surjection $F:ℤ^n→A$. Write $N=ker(F)$, and choose an
ambient integral basis $b_1,…,b_n$ and a basis of $N$ whose vectors
are nonzero integral multiples $a_j b_j$ of distinct ambient basis vectors.
An element $x∉N$ either has a nonzero coordinate outside those
basis indices, or has a coordinate at some index $j$ not divisible by
$a_j$. In the first case reducing that coordinate modulo an integer
greater than its absolute value kills $N$ but not $x$; in the second
case reducing it modulo $|a_j|$ does likewise. Both maps descend through
$F$ to finite cyclic group homomorphisms on $A$.

For every ordered pair of distinct elements of $T$, use this construction
to separate its difference from zero. Taking the product of the finitely
many cyclic group maps gives a homomorphism $f:A→Q$ into a finite
abelian group, injective on $T$. The Lean modules FiniteQuotient and
FiniteSeparation prove this lemma using the actual Smith normal form
basis of Mathlib and the quotient-kernel linear equivalence. No assumption
of residual finiteness is imported.

**Transfer lemma.** Let $S$ be any nonempty finite subset of $A$, and
$L=w(E(M))$ the finite label set. Choose the finite test set

$$
T=S∪(S-S)∪(S-S+S)∪(L-L).
$$

Take a finite separating homomorphism $f$ as above, injective on $T$.
Let $H=stab(S)$ and $H'=stab(f(S))$.
The restriction to $S$ is injective, so $|f(S)|=|S|$.
Clearly $f(H)⊆H'$. Conversely, if $q∈H'$, choose
$s_0∈S$. There is $s_1∈S$ with $q+f(s_0)=f(s_1)$.
Thus $q=f(g)$ for $g=s_1-s_0$. For each $s∈S$, because
$q+f(s)∈f(S)$, there is $t∈S$ with $f(g+s)=f(t)$.
Both $g+s$ and $t$ lie in $T$, so $g+s=t$. Consequently
$g+S⊆S$, and finite cardinality gives $g+S=S$, so $g∈H$.
Hence $f(H)=H'$, and $H⊆S-S⊆T$ implies that the
restriction of $f$ is a bijection from $H$ onto $H'$.
In particular $|H|=|H'|$.

For any two labels $x,y∈L$, the condition $x-y∈H$ implies
$f(x)-f(y)∈H'$. Conversely, if the latter holds, write
$f(x-y)=f(h)$ with $h∈H$. Both $x-y$ and $h$ are in $T$,
so injectivity gives $x-y=h∈H$. The partition of $E(M)$ into
nonempty weight-coset inverse images is therefore exactly the same
before and after applying $f$. The ranks summed over these classes
are identical.

The weight set of bases for $f∘w$ is $f(S)$, by additivity.
We may apply the finite-group theorem to $Q$ because its finite
order is nonzero in any characteristic-zero field. The transfer lemma
shows that the resulting inequality is literally the one for $A$,
and hence for the original arbitrary group $G$. This is the theorem
schrijver_seymour_representable_any_group.

In Lean, anyBaseSums is the finite image of all actual matroid bases.
The finite family activeClasses contains exactly the distinct nonempty
inverse images of weight cosets. Module AnyGroupFidelity proves that
the stabilizer is finite whenever $S$ is nonempty and that
activeRankSum is exactly the sum over occupied cosets of $G/H$.
Unoccupied cosets have rank zero. Thus this representation of the
original sum remains exact for infinite groups. Module GroupTransfer
checks cardinal, stabilizer and rank preservation simultaneously, and
AnyGroupAllFields checks the final algebraic-closure base change for
every characteristic-zero field.

## Source and scope

- A. Schrijver and P. D. Seymour, [*Spanning Trees of Different Weights*](https://ir.cwi.nl/pub/1609/1609D.pdf), DIMACS Series in Discrete Mathematics and Theoretical Computer Science 1 (1990), pp. 281–288, Conjecture 4.2 (p. 288). The original alternative states the bound in the absence of a nonzero period; the full stabilizer form follows by quotienting. Their Theorem 2.1 establishes the prime-order case and the final page records rank two and certain nonprime cases. No novelty is claimed to these.
- M. DeVos, L. Goddyn, B. Mohar, [*A Generalization of Kneser's Addition Theorem*](https://www.sfu.ca/~mdevos/papers/capital.pdf), proves the uniform-matroid-with-parallel-elements case. Their earlier [2006 abstract](https://www2.cms.math.ca/Events/CMS-SMM-2006/abs/pdf/gt-lg.pdf) records the cyclic prime-power and product-of-two-primes cases.
- S. Liu and C. Xu, [*On the Congruency-Constrained Matroid Base*](https://chaoxu.prof/files/papers/matroid-congruency-constraint.pdf), Conjecture 5.5 and Lemma 5.7, describe the conjecture and known group cases. The later work [arXiv:2610.32798](https://arxiv.org/abs/2610.32798) bypasses the conjecture for a proximity result, not a resolution of this bound.
- A. Ferudun, [*The Schrijver–Seymour Bound for Four Weight Classes*](https://eulersolve.org/papers/opg-369/), 2026 unrefereed note, gives a limited four-weight result, not the arbitrary representable case.

Exact source, recent literature and searches for representable/linear/Fourier/determinant versions were checked. No earlier proof of this representable case, including arbitrary abelian groups in characteristic zero, was located. This is not a claim of absolute bibliographic priority or independent peer review. The unrestricted nonrepresentable-matroid conjecture remains outside the proven scope.
