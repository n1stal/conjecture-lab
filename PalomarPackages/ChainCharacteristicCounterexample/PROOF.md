# A rank-four counterexample to Lazzaro–Wakefield–Weiss Conjecture 4.7

**Result.** Conjecture 4.7 of Gary Lazzaro, Max Wakefield and Jason Weiss, [Chain characteristic polynomials of matroids](https://arxiv.org/abs/2508.04789), arXiv:2508.04789v1 (6 August 2025), is false. We construct a finite simple rank-four matroid for which the coefficients at degrees 1, 2 and 3 of the second diagonal chain characteristic polynomial violate log-concavity. The counterexample uses an explicit partial-spread construction, adapted from the hyperplane-coalescence method of Bérczi, Coron, Eur and Li, [Chow polynomials and chain polynomials of matroids are not log-concave](https://arxiv.org/abs/2610.17135), §3 and Appendix A. Their chain polynomial is the order-complex f-polynomial, not the chain characteristic polynomial considered here. This proof credits that construction mechanism and answers the distinct conjecture.

## 1. The exact coefficients under consideration

For a finite matroid \(M\) on ground \(E\), of rank \(r\), the source Definition 1.1 gives

\[
  \chi_M^2(t,t)=\sum_{A\subseteq B\subseteq E}(-1)^{|A|+|B|}t^{2r-r(A)-r(B)}.
\]

Write \(a_j=[t^j]\chi_M^2(t,t)\). The conjecture demands \(a_j^2\ge a_{j-1}a_{j+1}\); taking absolute values yields the same inequalities for the alternating coefficient signs (source Corollary 1.8). We prove \(a_2^2<a_1a_3\).

The source Theorem 1.2 identifies the polynomial as
\[
 \chi_M^2(t,t)=\sum_{F\le G\text{ flats}}\mu(F,G)t^{2r-r(F)-r(G)}.
\]
For completeness, group the original subset-pair sum by \(\operatorname{cl}(A)=F\), \(\operatorname{cl}(B)=G\), calling this signed sum \(w(F,G)\). For flat \(Y\), summing \(w(F,G)\) over \(G\subseteq Y\) gives a sum over \(A\subseteq B\subseteq Y\) with \(\operatorname{cl}(A)=F\). For fixed \(A\), the sum over \(B\) is zero unless \(A=Y\), in which case it is one. Thus \(\sum_{F\le G\le Y}w(F,G)=\mathbf1[F=Y]\); also \(w(F,G)=0\) unless \(F\le G\). This is the defining recurrence of the Möbius function, derived directly from the literal source polynomial in Lean.

For rank four let \(N,L,H\) be the numbers of flats of ranks 1,2,3, and let \(I_{12},I_{13},I_{23},I_{123}\) count strict flags of the indicated ranks. For a rank-two flat, the Möbius value to the top is its number of containing rank-three flats minus one. For a rank-one flat and a containing rank-three flat, the Möbius value is the number of intermediate rank-two flats minus one. Applying the recurrence again from rank one to the top gives
\[
 a_3=-(N-I_{12}+I_{123}-I_{13}+I_{23}),\quad
 a_2=H+I_{23}-L,\quad a_1=-H.
\]
These formulas are checked from the subset-pair definition in `ChainCoeff`, `ChainFlags`, and `ChainRankFour`, not assumed or tested on a finite list of matroids.

## 2. Construction of the matroid

Fix \(q=1019\), a prime congruent to 3 modulo 4. Let \(F=\mathbb F_q\), \(K=F^2\), and \(V=K\times K=F^4\). The ground set \(E=V\sqcup K\) has ordinary points in the first summand and tags in the second. Define \(J(u,v)=(-v,u)\). For \(a,b,c\in K\), the affine graph plane
\[
  P(a,b,c)=\{(x, x_1a+x_2(Ja+b)+c): x=(x_1,x_2)\in K\}
\]
is an ordinary affine plane of dimension 2; tag it with \(b\). These graph planes are all distinct: their graph functions identify \(c\) by evaluation at zero, \(a\) at \((1,0)\), and \(b\) at \((0,1)\). There are \(q^6\) such planes. Each graph plane is an actual `AffineSubspace` over \(F\) of dimension 2, verified by its injective affine map.

A line in ordinary affine space is *vertical* if its first coordinate in \(K\) is constant. Given two ordinary points \((x,y),(x',y')\) with \(x\ne x'\), and a tag \(b\), there is exactly one graph plane tagged \(b\) containing them. Indeed, writing \(d=x'-x\), the equation
\[
 (d_1I+d_2J)a=y'-y-d_2b
\]
has unique solution because the determinant is \(d_1^2+d_2^2\ne0\): otherwise \(-1\) would be a square in \(F\). The translation \(c\) is then uniquely determined. This uses only prime-field arithmetic, no spread-packing existence theorem. Lean checks primality, nonsquareness via Fermat's little theorem, the linear graph map, and its unique completion.

Declare the rank-two lines of our prospective matroid to be all ordinary affine lines and all two-element sets containing at least one tag. The rank-three hyperplanes are:

1. Every ordinary affine plane, augmented by its tag if it is one of the graph planes \(P(a,b,c)\).
2. Every vertical ordinary line augmented by an arbitrary tag.
3. Every set containing one ordinary point and two distinct tags, and every three-element set of distinct tags.

Every distinct pair belongs to exactly one rank-two line. Every listed hyperplane contains the full line through any distinct pair in it. Further, every noncollinear triple belongs to exactly one listed hyperplane: three ordinary noncollinear points span a unique affine plane; two ordinary points plus a tag either lie on a vertical line or have a unique tagged graph plane by the preceding invertibility argument; two or three tags force the listed small triple. Every listed hyperplane contains a noncollinear triple and is proper. These assertions are verified for the actual finite affine geometry in `GeoModel` through `GeoPlaneRank`.

Now define independent sets to be sets of at most two points, noncollinear triples, and four-element sets containing no collinear triple and not contained in any listed hyperplane. No larger set is independent. Heredity is immediate. For augmentation, let \(I,J'\) be independent with \(|I|<|J'|\). If \(|I|\le1\), choose any new element of \(J'\). If \(|I|=2\), choose an element of \(J'\) outside the unique line through \(I\), since \(J'\) contains an independent triple. If \(|I|=3\), choose an element of \(J'\) outside the unique containing hyperplane; such a point cannot complete a collinear triple with any pair in \(I\), because the hyperplane is closed under lines. The result is independent. This gives an actual Mathlib `Matroid` via the finite independence axioms. Its rank is exactly four: a noncollinear triple in a proper hyperplane can be augmented by an exterior point. Rank-one flats are singletons, rank-two flats are precisely the declared lines, and rank-three flats precisely the declared hyperplanes; each is generated by its independent pair or triple, and the unique-completion rules identify its closure. `Incidence4`, `IncidenceFlats` and `IncidenceFlagBridge` prove these assertions generically, then apply them to the explicit geometry.

## 3. Counts and bounds

There are \(q^4\) ordinary points and \(m=q^2\) tags. Let \(W_2,W_3\) be the numbers of ordinary affine lines and planes, and \(V_2\) the number of vertical lines. Exact counts by ordered pairs and noncollinear triples yield
\[
 W_2=q^3(q^3+q^2+q+1),\qquad W_3=q^2(q^2+1)(q^2+q+1),\qquad V_2=q^3(q+1).
\]
In particular \(W_2\le2q^6\), \(q^6\le W_3\le2q^6\), \(V_2\le2q^4\). The Lean proof directly obtains these bounds by finite injections; the lower bound on planes follows from the injective graph parameters. Every ordinary affine plane has \(q^2\) points and exactly \(q^2+q\) ordinary lines, each of size \(q\). Every tagged graph plane adds only one tag and at most \(q^2\) ordinary-tag lines. Every vertical tagged line has \(q+1\) points and at most \(q+1\) lines. Every small three-point plane has at most three lines.

There are at most \(q^6+\binom{m}{2}\) tag-containing pair lines, at most \(V_2m\le2q^6\) vertical tagged hyperplanes, and at most \(R=q^4\binom{m}{2}+\binom{m}{3}\le q^8\) small planes. The distinct planes containing one ordinary point and two tags alone number \(q^4\binom{m}{2}\ge q^8/3\). Consequently
\[
 q^8/3\le H\le 2q^8,\quad L\le3q^8,\quad I_{12}\le3q^7,\quad I_{23}\le8q^8.
\]
For the last bound, add \((2q^2+q)W_3\), \((q+1)V_2m\), and \(3R\); the sum is at most \(7q^8+4q^7+2q^6\le8q^8\). The bound on \(I_{12}\) uses \(qW_2+2(q^6+\binom m2)\le3q^7\).

Within any containing plane, every point lies on some line within that plane (choose another point and use the closure property). Thus the sum of the sizes of those lines is at least the plane's size. For an ordinary affine plane, possibly with one tag, the sum of line sizes minus its size is at least
\[
 q(q^2+q)-(q^2+1)=q^3-1\ge q^3/2.
\]
These planes are pairwise distinct and number at least \(q^6\). All other planes contribute nonnegatively. Summing gives \(I_{123}-I_{13}\ge q^9/2\).

Finally, the exact low-degree coefficient identities imply
\[
 -a_3\ge q^9/2-3q^7\ge q^9/3,\quad |a_2|\le 10q^8,\quad -a_1=H\ge q^8/3.
\]
Here \(q=1019>900\). Hence
\[
 a_1 a_3\ge q^{17}/9>100q^{16}\ge a_2^2.
\]
This is the required strict failure of log-concavity and refutes Conjecture 4.7 in its entirety. No finite numerical test of a restricted conjecture is involved: the explicit matroid is a witness to the negation of the original universal assertion.

## 4. Priority and verification scope

Exact-name, conjecture-number and Möbius-polynomial literature searches as of 2 December 2026 did not locate an earlier full resolution. The related October 2026 preprint of Bérczi–Coron–Eur–Li uses hyperplane absorption to disprove real-rootedness/log-concavity of Chow, augmented Chow, chain and order-complex h-polynomials, but those are distinct invariants. Our contribution applies a partial-spread variant to the second chain characteristic polynomial and establishes the exact source conjecture's negation. No priority claim about the coalescence method itself is made. The checked proof uses actual Mathlib matroids, affine subspaces and finite sets, and the literal sum over all nested subsets. It relies only on standard Lean axioms and avoids enumerating the very large ground set. No human peer review or original-author endorsement is claimed.
