# Which normalized Ehrhart vectors can accumulate?

**Jaime Nistal** · 2 December 2026
Research and formalization with OpenAI Codex. This is a machine-checked proof, not a claim of human peer review.

## 1. Statement

Let \(P\subset\mathbb R^d\) be a full-dimensional lattice polytope and \(L_P(m)=|mP\cap\mathbb Z^d|\). Its Ehrhart numerator satisfies
\[
 h^*(P,t)=(1-t)^{d+1}\sum_{m\ge0} L_P(m)t^m .
\]
The associated probability vector has entries \(h^*_j(P)/(d!\operatorname{vol}_d P)\), \(0\le j\le d\). All volumes here are ordinary Lebesgue volumes in the indicated standard coordinates. In particular, the factor \(d!\) is **not** included a second time in a slice volume.

**Theorem.** Fix \(d\ge2\). The Euclidean accumulation points of these vectors are exactly the following vectors. Choose \(r\ge0\), \(k\ge1\) with \(r+k=d\); a finite set \(Y\subset\mathbb Z^r\); and a nonempty compact convex set \(C_b\subset\mathbb R^k\) for each \(b\in Y\). Set
\[
 K=\operatorname{conv}\bigcup_{b\in Y}\{b\}\times C_b,\qquad
 S(m)=\sum_{a\in\mathbb Z^r}
       \operatorname{vol}_k\{v:(a,v)\in mK\}.
\]
Require \(\operatorname{vol}_d K>0\). There is **no** full-dimensionality assumption on an individual \(C_b\), or on a section of \(mK\). The proposed vector is
\[
 p_j=\frac{\sum_{m=0}^j(-1)^{j-m}\binom{d+1}{j-m}\,S(m)}
                 {d!\operatorname{vol}_d K},\qquad 0\le j\le d.
\tag{1}
\]
Only finitely many transverse lattice indices can contribute to each \(S(m)\), since they lie in \(m\operatorname{conv}Y\). The bodies live in finite-dimensional Euclidean spaces but range over arbitrary compact convex sets. Formula (1) is **not** a finite list of numerical parameters.

Every choice of data has the following concrete realizing sequence:
\[
 Q_q=\operatorname{conv}\bigcup_{b\in Y}
       \left(\{b\}\times\{\lfloor qv\rfloor:v\in C_b\}\right),\qquad q=1,2,\ldots,
\tag{2}
\]
with coordinatewise floor. Each \(Q_q\) is the hull of finitely many integer vectors. The volumes tend to infinity and the normalized numerator vectors tend to (1). Discarding finitely many initial terms of zero volume is harmless.

This is a nonlimiting geometric criterion and a construction, not a proposed decision algorithm for a numerical input vector. In particular we do not claim a finite collection of inequalities on the \(p_j\), uniqueness of the model, or a classification of lattice polytopes up to isomorphism.

## 2. Why (2) works

Scale the last \(k\) axes of \(Q_q\) back by \(q\). Over each \(b\) use the convex hull of \(q^{-1}\lfloor qC_b\rfloor\) as the new layer. These layer hulls and \(C_b\) have Hausdorff distance at most \(1/q\) in the supremum norm: rounding gives one inequality, and the closed \(1/q\)-neighborhood of a convex set is convex, giving the other. The full mixed hulls converge too.

Fix \(m\ge0\) and a base lattice point \(a\in m\operatorname{conv}Y\). A point in its section has free part of the form \(m\sum_b\lambda_b v_b\), where \(\lambda_b\ge0\), \(\sum_b\lambda_b=1\), \(\sum_b m\lambda_b b=a\), and \(v_b\in C_b\). Conversely every such combination belongs to the section: in a general convex combination, combine the terms over each common base point using convexity of its layer, and choose any element of a layer having zero coefficient. Keeping the same coefficients when approximating each \(v_b\) gives two-sided tracking of sections with error \(m/q\), including boundary base indices. Empty sections remain empty when their defining coefficient set is empty.

For moving compact convex sets \(T_q\) converging in Hausdorff distance to \(T\subset\mathbb R^k\), \(q^{-k}|T_q\cap q^{-1}\mathbb Z^k|\to\operatorname{vol}_kT\). Indeed, each grid point represents a half-open grid cube of volume \(q^{-k}\); cubes intersecting a fixed sufficiently large box have uniformly bounded total volume. Outside \(\partial T\), the cube containing \(x\) eventually has its designated endpoint in \(T_q\) exactly when \(x\in T\). For interior points this follows by convex separation: a supporting half-space which misses the point cannot approximate a whole ball around it. For exterior points it follows from the Hausdorff upper bound. The boundary of a compact convex set is Lebesgue-null, also when the set is lower-dimensional. Dominated convergence proves the assertion. The same interior argument gives convergence of full-body volumes.

Sum over the finitely many base indices. This proves \(L_{Q_q}(m)/q^k\to S(m)\) for every \(m\), and \(\operatorname{vol}_d(Q_q)/q^k\to\operatorname{vol}_d K>0\). Finite coefficient extraction gives (1). This proves sufficiency without any condition that a chosen slice avoid the lattice or the boundary.

## 3. Normalize an arbitrary sequence

Translate each integral polytope by one of its vertices. Neither lattice counts at integer dilates nor volume changes. Among all square matrices formed from \(d\) vertex columns, take \(A_n\) maximizing the absolute determinant. Positive volume guarantees that such a matrix of nonzero determinant exists. Multiplication by \(A_n^{-1}\) takes the selected vertices to \(e_1,\ldots,e_d\) and the zero vertex to zero. For any other vertex \(v\), each coordinate of \(A_n^{-1}v\) is a column-replacement determinant divided by \(\det A_n\); hence it lies in \([-1,1]\).

Write \(U_n\) for the normalized vertex set and \(D_n=\operatorname{conv} U_n\). Thus every \(D_n\) contains \(\Delta=\operatorname{conv}(0,e_1,\dots,e_d)\) and is contained in the fixed cube. For sequences with volume tending to infinity, \(|\det A_n|\to\infty\), by the upper cube-volume bound. The lower simplex bound is important later: positivity cannot silently be lost in a Hausdorff limit.

The actual lattice in the new coordinates is \(A_n^{-1}\mathbb Z^d\). It contains \(\mathbb Z^d\), so its image \(G_n\) in \(\mathbb T^d=\mathbb R^d/\mathbb Z^d\) is a finite subgroup. It has \(|\det A_n|\) elements (equivalently, count the cosets of \(A_n\mathbb Z^d\) in \(\mathbb Z^d\)). The annihilator lattice of \(G_n\) in the character lattice \(\mathbb Z^d\) is the integer row lattice \(M_n\) of \(A_n\): in particular \(x\bmod\mathbb Z^d\in G_n\) if and only if \(A_nx\in\mathbb Z^d\). This exact membership, not just equidistribution in a bounding box, identifies actual Ehrhart counts.

## 4. Extract a discrete-by-continuous limit

Pass to a subsequence on which the predicate \(w\in M_n\) stabilizes for each \(w\in\mathbb Z^d\); the lattice is countable. The eventual members form a subgroup \(M\). Since \(M\) is finitely generated, \(M\subseteq M_n\) eventually, simultaneously for all its elements. In particular \(G_n\subseteq H:=\operatorname{ann}(M)\) eventually. On each character \(w\), the integral against uniform measure on \(G_n\) is 1 if \(w\in M_n\) and 0 otherwise. Its limit is the corresponding Haar integral on \(H\). Character polynomials are dense in the continuous functions on the compact torus, so the measures converge weakly to Haar probability on \(H\). The requisite annihilator separation is also proved in the formalization; it is not assumed as a formal axiom.

In an integral unimodular basis for the character lattice, Smith normal form identifies
\[
 H\simeq \left(\prod_{\ell=1}^r\mathbb Z/e_\ell\mathbb Z\right)\times\mathbb T^k,\qquad r+k=d.
\]
Write \(B=\prod_{\ell=1}^r e_\ell\), allowing \(B=1\). If \(k=0\), all the \(G_n\) eventually lie in a fixed finite set, contrary to \(|G_n|\to\infty\). Thus \(k\ge1\). In the corresponding linear chart, multiply the first \(r\) real coordinates by \(e_1,\ldots,e_r\). Call this real linear map \(T\); its absolute determinant is \(B\). For any physical grid point, \(T\) has **integer** first coordinates. A fixed integer base \(a\) determines the finite-group coset indexed by \((a_\ell/e_\ell\bmod1)_\ell\). Each such finite-group element has Haar weight \(1/B\).

All transformed normalized vertices \(T U_n\) lie in the same compact set. There are finitely many possible integral base coordinates. A subsequence therefore has exactly the same base support \(Y\). For each \(b\in Y\), convexify the free coordinates in that layer. These are nonempty compact convex subsets of a common ball. Blaschke compactness, simultaneously over the finite \(Y\), supplies limiting compact convex sets \(C_b\). Convexifying a layer before taking the whole hull does not change it. By the argument of §2 the mixed hulls \(K_n=T D_n\) converge to \(K\), and so do their volumes. Since \(D_n\supseteq\Delta\), \(\operatorname{vol}_dK\ge B\operatorname{vol}_d\Delta>0\).

## 5. Count sections on the actual finite subgroups

Fix \(m\) and \(a\in\mathbb Z^r\). The sections of \(mK_n\) over \(a\) track the corresponding section \(C\) of \(mK\) by the fixed-base weighted-combination argument. The exact counting statement is
\[
 \frac{\#\{x\in A_n^{-1}\mathbb Z^d\cap mD_n : (Tx)_{\rm base}=a\}}{|G_n|}
       \longrightarrow \frac{\operatorname{vol}_k C}{B}.
\tag{3}
\]
Here is how to justify (3) without assuming that reduction modulo the torus is injective on the whole section. Partition the free space by the half-open unit boxes \(t+(0,1]^k\), \(t\in\mathbb Z^k\). Only a fixed finite set of boxes is needed for all sufficiently late sections. In one such box each torus point has a unique lift, and one specified base and one lifted free vector specify one physical point. This is an actual bijection. The lift-to-box map is continuous off its seams, which have Haar measure zero; the discrete base class is open and closed. Thus weak Haar convergence passes through this lift. For varying convex sections, test closed outer neighborhoods to get the upper bound. For the lower bound, any point a fixed positive distance inside the limit section is eventually in the approximating sections by the same separation argument as in §2. Equivalently, apply the upper bound to the moving complements after shrinking the interior. The section boundary is null in the \(k\) free dimensions even if its volume vanishes. The limiting mass in the chosen box equals \(B^{-1}\operatorname{vol}_k(C\cap(t+(0,1]^k))\). Summing over boxes proves (3). In particular no contribution was lost from physical points lying on transverse hyperplanes; exactly these contributions can distinguish non-Eulerian limits.

Summing (3) over the possible \(a\) gives \(L_{P_n}(m)/|G_n|\to S(m)/B\). The absolute determinant of the return map \(A_n T^{-1}\) is \(|G_n|/B\), hence \(\operatorname{vol}_d P_n/|G_n|\to\operatorname{vol}_d K/B\). After taking the finite differences and dividing, the factors \(B\) cancel, proving (1) in the necessary direction.

## 6. Why this is the topological accumulation set

We include this step rather than assume that all interesting sequences have growing volumes. In fixed dimension, only finitely many different normalized vectors occur with volume bounded above by a given constant. This is also a consequence of the bounded-volume finiteness of Lagarias and Ziegler and is used in the original paper's Proposition 3.16. In the formal proof, it follows directly from the normalization above: \(D_n\supseteq\Delta\) bounds \(|\det A_n|\) from above when the original volume is bounded. If it is at most \(N\), then each coordinate of each \(G_n\) is annihilated by \(N!\); thus there are only finitely many possible \(G_n\). Inside the fixed cube only finitely many representatives of these torus points occur (partition the cube into half-open unit tiles). Hence there are only finitely many possible \(U_n\); the pair \((G_n,U_n)\) determines all counts and the normalized volume. A converging sequence of vectors different from its limit therefore escapes every bounded-volume class. This proves the necessity of the growing-volume step for every *Euclidean accumulation point*.

Conversely, an attained vector at positive volume has first coordinate \(1/(d!\operatorname{vol} P)>0\). Along the realizing sequence (2) this coordinate tends to zero, so the limiting vector is genuinely an accumulation point, not just a limit of repetitions of a single attained vector. This completes the proof.

## 7. A two-dimensional check (illustration, not a separate formal claim)

In dimension 2 the set is \(\{(0,1,0)\}\cup\{(0,1-a,a):1/4\le a\le1/2\}\). The case \(r=0\) gives the Eulerian limit \(a=1/2\). For \(r=k=1\), translate the base interval to \([0,W]\). The upper and lower boundaries of the planar layer hull are piecewise linear with breakpoints at integers. If \(\ell_i\) is the vertical length at \(i\) and \(A\) is the area, summing the trapezoids in the interval gives
\[
 S(1)=A+(\ell_0+\ell_W)/2,\quad S(2)=4A+\ell_0+\ell_W,\quad
 a=\tfrac12-(\ell_0+\ell_W)/(4A).
\]
For \(W=1\) this gives \(a=0\). For \(W\ge2\) concavity gives \(A\ge W(\ell_0+\ell_W)/2\), hence \(a\ge1/4\). Conversely the centered fibres of lengths \(t,1,t\) at \(0,1,2\), \(0\le t\le1\), give \(a=1/[2(1+t)]\). This planar answer is consistent with the classical Scott bound on boundary vs. interior lattice points and the known classification of Ehrhart data of polygons. The new claim here concerns **all** fixed dimensions, not the rediscovery of a planar bound.

## Formal statement and sources

The selected statement is `BraunQuestion.braun_question_5_3` in `Solution.lean`. Its independently elaborated `Challenge.lean` imports only mathlib and spells out the counting formula, ordinary Euclidean accumulation point, mixed slices, and rounding construction. See `PRIOR_ART.md` for credit and novelty boundaries and `VERIFY.md` for reproduction. No claim is made for growing ambient dimension.

## Further finite-data characterization (version 2)

[The supplementary proof](INTERVAL_CLOSURE.md) shows that the complete accumulation set is also the closure of the countably parametrized finite integer-vertex laws with exactly one continuous interval coordinate. This stronger approximation description is additional to the exact mixed-body representation and constructive realizing sequences proved above.
