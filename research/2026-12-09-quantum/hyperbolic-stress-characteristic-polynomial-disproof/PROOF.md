# A five-point hyperbolic stress with nonreal characteristic roots

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof and exact rational certificate independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.
## Disproof of both Lizhao Zhang's Conjectures 3.6 and 3.8

### Exact problem and prior work
Lizhao Zhang, *Rigidity and Volume Preserving Deformation on Degenerate Simplices*, arXiv:math/0702601v4 (first submitted February 21, 2007; revised 2018), https://arxiv.org/pdf/math/0702601, Discrete & Computational Geometry 60 (2018), DOI https://doi.org/10.1007/s00454-017-9956-x. In §3.1, p26, lines1898–1902, after proving real-rootedness and signs in Euclidean space (Theorem3.4) and numerically testing some n=2 hyperbolic examples, the author conjectures:
* Conjecture 3.6: in the hyperbolic case, the characteristic polynomial f of a degenerate (n+1)-simplex is real-rooted, and for s positive coefficients in its 1-stress, f has one zero, s−1 positive and n+1−s negative roots.
* Conjecture 3.8, §3.2, p26, lines1903–1952: the generalized f for m≥n+2 points with a 1-stress in H^n also is real-rooted.

Their exact original degenerate simplex has n+2 vertices in H^n, each n-face nondegenerate (general position), and the unique (up to scale) linear dependence of their hyperboloid vectors, all coefficients nonzero (p2 eq1.1). This is not a polynomial-coefficient stand-in. We construct five actual points in H^3 with all tetrahedral faces nondegenerate and their exact nonzero 1-stress. The resulting polynomial has one zero and a nonreal conjugate pair, refuting both universal conjectures.

The Euclidean theorem remains untouched. We use only the author's exact invariant formula (2.16), classical hyperbolic cosine-law geometry, and rigorous rational enclosures of a short list of logarithms and arctangents. The author reports numerical evidence for n=2, not a proof in the hyperbolic setting. Expanded searches of exact title, Conjectures3.6/3.8, characteristic polynomial degenerate simplices, current 2026 literature and public registries Conjectures.io, LTS, Palomar, aiXiv, Hexagon, EvidencePress, TrureTuring, MathDB found no direct earlier resolution; priority provisional. Their later 2018/23 papers on lifting and volume rigidity are different questions.

## 1. Five actual hyperboloid points and their 1-stress

Use exactly the author's Lorentzian convention on R^{3,1}: ⟨x,y⟩=−x_0 y_0+x_1 y_1+x_2 y_2+x_3 y_3. H³ is the future unit sheet ⟨x,x⟩=−1, x_0>0. Set
 R=log2, S=log10, t=9/10.
Then
 cosh R=5/4, sinh R=3/4, cosh S=101/20, sinh S=99/20.
Let n_j, j=1,2,3, be the three unit spatial directions with third coordinate t and azimuths 0,2π/3,4π/3:
 n_j=(sqrt(1−t²)cos(2π(j−1)/3), sqrt(1−t²)sin(2π(j−1)/3), t).
These satisfy Σ_j n_j=(0,0,3t) and ⟨n_i,n_j⟩_Euclidean=(3t²−1)/2 for i≠j.

Define five actual future-sheet points
 A_0=(1,0,0,0),
 A_j=(cosh R, sinh R n_j) for j=1,2,3,
 A_4=(cosh S,0,0,−sinh S).
All satisfy the required hyperboloid equation, with positive time coordinate. They are distinct. Their exact 1-stress is
 α_0=−2559/440, α_1=α_2=α_3=1, α_4=9/22.
Indeed the spatial sum of weighted vertices A_j, j=1,2,3, points along the positive third axis with coordinate 3t sinh R; it is canceled by α_4 sinh S, since (9/22)(99/20)=81/40=3(9/10)(3/4). The time coordinate sum is
 α_0+3(5/4)+(9/22)(101/20)=0.
Thus Σ_i α_i A_i=0 precisely, as required by Zhang eq(1.1). All coefficients are nonzero, four positive and one negative.

General position: A_0 together with A_1,A_2,A_3 are linearly independent in R^4. The last three spatial directions are independent, since their planar azimuthal projections form a noncollinear regular triangle and their common nonzero third coordinate gives an affine plane not through the origin. Equivalently their sum is a nonzero axis vector, and their pairwise differences span the other two axes. Hence the five-column matrix has rank4 and one-dimensional kernel spanned by the displayed stress with no zero coordinate. Every four-column submatrix is independent, for otherwise there would be a nonzero kernel vector with some missing coordinate. Thus every actual tetrahedral face is nondegenerate in H³, as required in the original conjecture.

## 2. Exact coefficients from edge and triangle data

For the author's characteristic polynomial f and κ=−1, Definition2.16 eq(2.16) gives, for k≤4,
 c_k = −(k+1)(k−1)! Σ_{|I|=k} (∏_{i∈I}α_i) ||F_I|| Vol_{k−1}(F_I),    (1)
where F_I is the actual geodesic face on those k vertices, and their pseudo-volume ||F_I||=sqrt(|det(⟨A_i,A_j⟩)_{i,j∈I}|) is defined on p9 lines505–515. Here c_0=1. For a vertex, the pseudo-volume and the zero-dimensional volume are both 1. Therefore
 c_1=−2 Σ_i α_i=1059/220.

The only four distinct hyperbolic cosh distances, using cosh dist(A_i,A_j)=−⟨A_i,A_j⟩, are:
 u=cosh R=5/4, for A_0 to A_j, j=1,2,3;
 v=cosh S=101/20, for A_0 to A_4;
 w=1+(3/2)(1−t²)sinh²R=3713/3200, between two different j=1,2,3;
 z=cosh R cosh S+t sinh R sinh S=7723/800, from A_j to A_4.
All are strictly greater than 1. These are exact rational numbers; no transcendental coordinate evaluation is needed.

For an edge whose distance cosh is x>1, the pseudo-volume is sqrt(x²−1), its length is arcosh x=log(x+sqrt(x²−1)). Put
 E(x)=sqrt(x²−1) log(x+sqrt(x²−1)).
For an actual triangle with pairwise distance cosh values x,y,z, its pseudo-volume is
 Δ(x,y,z)=sqrt(1+2xyz−x²−y²−z²).
The quantity under the square root is the absolute determinant of the 3×3 Lorentzian Gram matrix with diagonal −1 and off-diagonal −x,−y,−z. Since the three vertices are independent timelike vectors, it is positive. Its actual hyperbolic area is the classical angle-defect/Heron formula
 area=2 arctan[Δ/(1+x+y+z)].
For completeness, write angles A,B,C opposite the sides with cosh x,y,z. The hyperbolic cosine law gives
 cos A=(yz−x)/(sqrt(y²−1)sqrt(z²−1)),
 sin A=Δ/(sqrt(y²−1)sqrt(z²−1)),
and the cyclic versions. The sine expression follows by subtracting the square of the first from one and taking the positive square root. Expand cos(A+B+C) using these formulas: the numerator over (x²−1)(y²−1)(z²−1) is
 (yz−x)(xz−y)(xy−z)−Δ²[(yz−x)+(xz−y)+(xy−z)]
 = −(x−1)(y−1)(z−1)[(1+x)(1+y)(1+z)−Δ²],
a polynomial identity by expansion. With the angle-defect formula area=π−A−B−C, this yields
 cos(area)=1−Δ²/[(1+x)(1+y)(1+z)].
Then tan²(area/2)=Δ²/[2(1+x)(1+y)(1+z)−Δ²]=Δ²/(1+x+y+z)² by expanding the denominator. Since the area is between 0 and π, take the positive root and apply arctan. This derives precisely the area formula without any approximation. See also the standard derivation at https://www.maths.gla.ac.uk/wws/cabripages/hyperbolic/hareaproof.html.
Put
 T(x,y,z)=2Δ(x,y,z) arctan[Δ(x,y,z)/(1+x+y+z)],
the product pseudo-volume times actual area appearing in (1) at k=3.

Use a=α_0=−2559/440 and b=α_4=9/22. The count of each edge type and signed product of stress coefficients gives
 c_2 = −3[ a(3E(u)+bE(v)) + 3E(w)+3bE(z) ].              (2)
For triangles the four types are (A_0,two of A_1..A_3) in three ways, (A_0,one of A_1..A_3,A_4) in three ways, (A_1,A_2,A_3) in one way, and (two of A_1..A_3,A_4) in three ways. Thus
 c_3 = −8[ a(3T(u,u,w)+3bT(u,v,z)) + T(w,w,w)+3bT(w,z,z) ].      (3)
This uses the exact factorials −3 and −8 from source (1), and all actual face volumes.

Finally c_4=0 by the author's Remark2.17. It also follows directly here: because A_0 is a positive proportional combination of the four other hyperboloid vertices, the Klein model (divide spatial coordinates by positive time coordinate) shows A_0 is in the strict interior of their tetrahedron. The four tetrahedra from coning its four facets to A_0 partition the outer tetrahedron into disjoint interiors. The signed maximal minors of the five-column hyperboloid matrix span its one-dimensional kernel; hence the pseudo-volume of the tetrahedral face omitting i is a common positive constant times |α_i|. (For four columns, the absolute Lorentzian Gram determinant is the square of their ordinary determinant since the metric determinant is −1.) Multiplying that pseudo-volume by the stress product excluding i gives the same common signed factor ∏_j α_j times sign α_i. In (1) at k=4, the i=0 term therefore contributes minus the outer tetrahedron's volume and the four other terms plus the interior partition tetrahedra's volumes, which cancel exactly. Hence c_4=0 for this actual configuration.

The characteristic polynomial in Zhang §3 is consequently
 f(X)=X ( X³ − c_1 X² + c_2 X − c_3 ).                 (4)
We shall prove the cubic's discriminant is strictly negative.

## 3. Rigorous interval proof, no floating-point dependence

Here are integer rational enclosures for all analytic terms of (2),(3), with common output denominator Q=10^14. Every pair in the following table denotes a closed interval with exactly those two integer numerators divided by Q.
 E(u): [51986038541985, 51986038542259]
 E(v): [1139779621031673, 1139779621033508]
 E(w): [32892897491319, 32892897491535]
 E(z): [2840025625977142, 2840025625980909]
 T(u,u,w): [6621270508598, 6621270508624]
 T(u,v,z): [30799027670575, 30799027670677]
 T(w,w,w): [3803658833846, 3803658833866]
 T(w,z,z): [269488034582423, 269488034582762].

The enclosures follow from elementary directed rational arithmetic using the precise series below. A short standalone 37-line Node.js BigInt checker is supplied in the companion file:
 [certificate.js](certificate.js)
All endpoints of every arithmetic operation are integers divided by Q. There is no double-precision arithmetic in the mathematical certificate; loop counters/indexing only use ordinary machine integers within exact small ranges. It uses outward-rounded intervals for rational constants, addition/subtraction, multiplication, positive division and square roots. For sqrt([L/Q,U/Q]), the integer lower endpoint is floor_sqrt(LQ) and upper endpoint floor_sqrt(UQ)+1, by monotonicity. The floor_sqrt is the standard monotonically descending integer Newton iteration from a power-of-two upper bound.

Detailed transcendental bounds:
* For y>1 and z=(y−1)/(y+1)∈(0,1),
 log y = 2 Σ_{j=0}^∞ z^{2j+1}/(2j+1).
This follows by integrating the geometric series for 1/(1−z²); the positive remainder after N=180 terms is bounded by 2 z^{2N+1}/[(2N+1)(1−z²)], because every denominator of subsequent terms is at least 2N+1. The code evaluates the finite sum and this remainder by outward rounding; all values of y here satisfy the domain and the computed z intervals have upper endpoint strictly below 1.
* For 0≤z<1,
 arctan z = Σ_{j=0}^∞ (−1)^j z^{2j+1}/(2j+1).
This follows by integrating the alternating geometric series for 1/(1+z²). After the even number N=30 of terms, the partial sum is a lower bound and that sum plus the next positive term is an upper bound, by the alternating-series remainder theorem. The computed arctan argument intervals all lie in [0,1).

The exact arithmetic checker propagates the above enclosures through (2),(3), obtaining:
 c_1: [481363636363636,481363636363637]/Q
 c_2: [104033140190823,104033140234572]/Q
 c_3: [6572571708288,6572571721456]/Q.
In particular c_2∈[103/100,105/100], c_3∈[64/1000,68/1000] with wide margins, and c_1=1059/220 exactly.

The discriminant of the real cubic in (4) is
 D = c_1² c_2² − 4c_2³ − 4c_1³c_3 − 27c_3² + 18c_1c_2c_3.
Already the coarse rational enclosures above yield the upper bound
 D ≤ (1059/220)²(105/100)²
      − 4(103/100)³
      − 4(1059/220)³(64/1000)
      − 27(64/1000)²
      + 18(1059/220)(105/100)(68/1000)
    < −1.
The last strict comparison is rational arithmetic. The checker directly verifies the even tighter complete discriminant enclosure
 D∈[−294150536660702,−294150526625525]/10^14,
and asserts its upper endpoint is less than −1. This is an exact finite sign certificate, not an approximate polynomial root computation. The 180- and 30-term rational bounds are deliberately generous to make cancellation harmless.

A real cubic has negative discriminant if and only if it has one real simple root and a nonreal conjugate pair (the discriminant is the product of the squared pairwise root differences; with three distinct real roots it is positive, with a conjugate pair it is negative). So the polynomial (4) is not real-rooted.

## 4. Full original conclusion

The admissible actual 5-point hyperbolic configuration and 1-stress yield a characteristic polynomial having a nonreal conjugate pair. This disproves **Conjecture 3.6 in its entirety**, not merely a sign-count statement. In particular it has four positive stress coefficients but does not have the predicted three positive real nonzero roots. It also disproves **Conjecture 3.8**, because its more general setting explicitly includes m≥n+2 points and thus this case of equality. If one prefers strictly more points, add finitely many generic distinct hyperbolic points, choose their stress coefficients all nonzero and arbitrarily small, and solve the linear stress-sum equation by adjusting coefficients on any four independent original vertices. All original coefficients stay nonzero, every four-subset can be made independent by choosing new generic points, and the polynomial coefficients from (1) vary continuously. Non-real-rootedness persists under a sufficiently small real perturbation of a polynomial with a nonreal simple root (or closedness of the monic real-rooted locus); the author's generalized c_4=0 holds too. Thus the negative generalized answer is not restricted to exactly five points.

The exact BigInt interval checker has been independently replayed twice and matches all quoted integer enclosures. Native Lean verification is pending; priority provisional.

## Hyperbolic volume-angle kernels: exact point classification and uniform failure in transverse dimension at least three

## Scope and attribution

Lizhao Zhang, *Rigidity and invariance properties of a kind of degenerate simplices*, arXiv:math/0702601v4 (first posted 2007), published *Discrete & Computational Geometry* 60 (2018), DOI 10.1007/s00454-017-9956-x. Primary PDF: https://arxiv.org/pdf/math/0702601 . Section 2.5, Definition 2.8 p.11 (PDF index 10), introduces $g_F(P,Q)=(k+2)!\,dV_{k+2}(\widehat F)/d\theta_F$, where $F$ is a convex $k$-polytope, $\widehat F$ the join with $PQ$, and the dihedral angle at $F$ changes with every edge length except $PQ$ fixed. Lemma 2.9 gives additivity under subdivision of $F$. Corollary 2.12, p.12, gives the exact point kernel, restated as Eq. (2.26), p.21. Section 2.11 defines positive definite to mean positive semidefinite on every finite Gram matrix. Theorem 2.25 proves the $H^1$ point case, by Cauchy's determinant identity. Conjectures 2.27 and 2.28 on p.22 (PDF index 21, lines 1693 and 1703) assert respectively the point kernel is positive definite on $H^d$ for $d\ge2$, and the $k$-polytope kernel is positive definite on $H^d$.

Both conjectures are false. The point case is in fact positive semidefinite exactly in ambient dimensions 1 and 2. Moreover, for **every** nondegenerate compact convex $k$-polytope $F\subset H^d$ with $d-k\ge3$, including positive-dimensional $F$, we exhibit four points whose kernel matrix has a strictly negative all-ones quadratic form. This is separate from the characteristic-polynomial disproof in Section 3 of the same paper. No claim is made about general polytope kernels in transverse dimension 1 or 2. Curvature is normalized to $-1$; constant positive metric rescaling multiplies $g_F$ by a positive factor and preserves its sign.

Targeted exact searches (9 Dec 2026) for Zhang + title/Conjecture 2.27/2.28 + hyperbolic positive-definite kernel and counterexample, and indexed Conjectures.io/Palomar/Left to Solve, found no direct prior solution. These searches are not an exhaustive registry, and priority remains provisional.

## 1. The point kernel in all dimensions

Use hyperboloid $H^d=\{X:\langle X,X\rangle_L=-1, X_0>0\}$, Lorentz inner product with negative time coordinate. By isometry put $B=(1,0)$. The Poincaré ball variable $x\in\mathbb R^d$, $|x|<1$, has lift
$$
P(x)=\frac{(1+|x|^2,2x)}{1-|x|^2}.
$$
For $P=P(x),Q=P(y)$ and $r=|x|,s=|y|$, direct Lorentz calculation gives
$$
\langle P-B,Q-B\rangle_L=
\frac{4(x\cdot y-r^2s^2)}{(1-r^2)(1-s^2)},\qquad
1-\langle P,Q\rangle_L=
\frac{2(1-2x\cdot y+r^2s^2)}{(1-r^2)(1-s^2)}.
$$
Consequently the source's Eq. (2.26) is precisely
$$
g_B(P(x),P(y))=\frac{4(x\cdot y-r^2s^2)}{1-2x\cdot y+r^2s^2}
=2\left(\frac{1-r^2s^2}{1-2x\cdot y+r^2s^2}-1\right).
\tag{1}
$$
This includes diagonal points without a limiting ambiguity.

In $d=2$, identify the ball with the unit disk in the complex plane, write $x=re^{i\theta}, y=se^{i\phi}$. The elementary geometric series gives
$$
g_B(P(x),P(y))=4\sum_{l=1}^{\infty}r^ls^l\cos(l(\theta-\phi))
=4\sum_{l=1}^{\infty}\operatorname{Re}(x^l\overline{y}^l).
$$
Every summand is a real PSD kernel, the Gram kernel of $x\mapsto(\operatorname{Re}x^l,\operatorname{Im}x^l)$. The series converges absolutely on each finite matrix, so the matrix limit is PSD. The same follows for $d=1$ by restriction $the original proof already established (H^1)$.

In $d=3$, choose the six Poincaré coordinates $x_i\in\{\pm e_1/2,\pm e_2/2,\pm e_3/2\}$. Each radius is (1/2). By (1), the diagonal entry is (4/3), the antipodal entry is (-4/5), and all four entries to orthogonal directions are (-4/17). Thus each row sums to
$$
\frac43-\frac45-\frac{16}{17}=-\frac{104}{255}<0.
$$
The all-ones test vector has quadratic form $-208/85<0$. This is an exact rational counterexample using actual hyperboloid points $P(x)=(5/3,(\pm4/3)e_i)$. It embeds isometrically into every $H^d$, $d\ge3$. This proves the point classification and refutes 2.27, not merely a stronger variant.

## 2. General volume-angle kernel from Lorentz barycentric coordinates

Let $F\$ first be a nondegenerate $k$-simplex with actual hyperboloid vertices $A_0,\ldots,A_k\$ in its ((k+1))-dimensional Lorentz span $W$. Since $W\$ contains a future timelike vector, its orthogonal complement is Euclidean positive definite. Put $B\in W\cap H^d$ anywhere. Choose a unit $u\in W^\perp$, and another unit $v$ making angle $\thetain(0,\pi)$ with $u$. For $S>0$ set $C=\sqrt{1+S^2}$ and
$$
P=C B+Su,\qquad Q=C B+Sv.
$$
Both points are future unit timelike because $-C^2+S^2=-1$; they are actual points in $H^d$. The Lorentz products $\langle A_i,P\rangle=\langle A_i,Q\rangle=C\langle A_i,B\rangle$ do not depend on $\theta$. Hence all hyperbolic lengths except $PQ$ are fixed during the variation. The normal components to the geodesic $k$-plane of $F$ are $Su,Sv$, so the interior dihedral angle at $F$ is $\theta$ (the normal-section wedge between the rays toward (P,Q)). This is exactly the variation in Definition 2.8, and $\widehat F$ is a nondegenerate ((k+2))-simplex when $0<\theta<\pi$.

Let $m=k+2$, $p=(m+1)/2=(k+3)/2$, and take barycentric weights $(a_0,\ldots,a_k,b,c)$ on the standard $m$-simplex $\Sigma_m$, all nonnegative and summing to 1. Use coordinates with $a_0=1-\sum_{i=1}^k a_i-b-c$, standard Lebesgue $d\lambda=da_1\cdots da_k\,db\,dc$. The unnormalized future timelike vector and its positive Lorentz norm are
$$
Z=\sum_{i=0}^k a_iA_i+(b+c)CB+S(bu+cv),\quad
D=-\langle Z,Z\rangle_L
=D_0-S^2(b^2+c^2+2bc\,t),\quad t=\cos\theta,
$$
where $D_0=-\langle\sum a_iA_i+(b+c)CB,\sum a_iA_i+(b+c)CB\rangle_L$ is independent of $t$. Since $Z$ is a convex combination of future unit vectors, $D\ge1$ for all $t\in[-1,1]$, including limits: every pair satisfies $-\langle X,Y\rangle_L=\cosh d(X,Y)\ge1$.

The map $Z\mapsto Z/\sqrt D$ on the barycentric simplex parametrizes the geodesic simplex, as is seen by passage to the Klein model (ratios of the spatial coordinates to positive time coordinate). In a Lorentz orthonormal basis of the span of $A_0,\ldots,A_k,P,Q$, the volume density is
$$
\frac{|\det[A_0,\ldots,A_k,P,Q]|}{D^{(m+1)/2}}d\lambda.
$$
For completeness, differentiating $X=Z/\sqrt D$ in independent barycentric coordinates, the terms in each derivative along $Z$ vanish in the determinant $det[X,\partial_1X,\ldots,\partial_mX]$. This leaves $D^{-(m+1)/2}\det[Z,\partial_1Z,\ldots,\partial_mZ]$. The last determinant is the determinant of the original vertex columns, by subtraction of the $A_0$ column and barycentric linearity. The absolute determinant of $X$ and tangent columns equals their hyperbolic volume density since $X$ is a unit timelike normal and tangent vectors are Lorentz-orthogonal to $X$; the Gram determinant has negative sign and absolute square equal to this determinant squared. The projective map is one-to-one because the vertex columns are independent, and its image is precisely the simplex, so change of variables proves the formula.

Writing $\|F\|=\sqrt{|\det(\langle A_i,A_j\rangle_L)|}>0$, the vertex determinant is $\|F\|S^2\sin\theta$ in absolute value: subtract the $W$-components of $P,Q$, and their orthogonal normal matrix has determinant $S^2\sin\theta$ in the basis $u,(v-tu)/\sin\theta$. Therefore
$$
V_m(\widehat F)=\|F\| S^2\sin\theta\int_{\Sigma_m}D^{-p}\,d\lambda.
\tag{2}
$$
This formula is valid for the true hyperbolic volume, no Euclidean replacement. Since $D\ge1$, the integral and its derivative extend continuously to $	heta=0,\pi$; differentiation under the integral is justified on the compact barycentric simplex by its smooth positive denominator. The source's derivative thus supplies the natural endpoint values even for coinciding or collinear normal points. In particular its diagonal $P=Q$ is obtained at $	heta=0$ by varying the second point while its distances to $F$ stay fixed. Differentiating (2) gives
$$
\frac{g_F(P,Q)}{m!\,\|F\|S^2}
=\int_{\Sigma_m}\big[tD^{-p}-2pS^2bc(1-t^2)D^{-p-1}\big]d\lambda.
\tag{3}
$$
Here $\partial_\theta D=2S^2bc\sin\theta$, so the second term has a negative sign. This is the volume derivative at fixed non-$PQ$ edge lengths.

## 3. A uniform exact four-point negative test for every $F$ of codimension at least three

Assume $d-k\ge3$. Choose four unit vectors $u_1,\ldots,u_4\in W^\perp$ forming a regular tetrahedron centered at zero, i.e. $u_i\cdot u_j=-1/3$ for $i\ne j$. For example in an orthonormal 3-dimensional normal subspace use the four sign triples ((1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)), divided by $\sqrt3$. Set
$$
S^2=\frac{1}{4(p+1)}=\frac{1}{2(k+5)},\qquad P_i=CB+Su_i.
$$
For (3) let $D_-=D(t=1)$, $D_+=D(t=-1/3)$. At each barycentric tuple,
$$
D_+-D_-=\frac83 S^2bc,\qquad D_-\ge1,\qquad
\frac{D_+}{D_-}\le1+\frac23S^2,
$$
since $bc\le1/4$. For every row of the four-point kernel matrix, the integral in (3) of the row sum is
$$
D_-^{-p}-D_+^{-p}-\frac{16p}{3} S^2bcD_+^{-p-1}.
\tag{4}
$$
Indeed one diagonal term uses $t=1$ and three identical off-diagonal terms use $t=-1/3$, $1-t^2=8/9$. The mean-value theorem $or the integral of (-p x^{-p-1})$ bounds the first difference by $p(D_+-D_-)D_-^{-p-1}$. Hence (4) is at most
$$
\frac{8p}{3}S^2bc\left[D_-^{-p-1}-2D_+^{-p-1}\right].
$$
But
$$
\left(\frac{D_+}{D_-}\right)^{p+1}
\le\left(1+\frac23S^2\right)^{p+1}
\le e^{(p+1)(2/3)S^2}=e^{1/6}<2.
$$
The bracket is strictly negative. Thus (4) is nonpositive everywhere and strictly negative wherever $bc>0$, which is the whole barycentric interior of positive measure. Multiplying by the positive factor in (3) and integrating proves that every row sum is strictly negative, and the quadratic form on the all-ones vector is negative.

The proof works for every nondegenerate $k$-simplex. For a compact convex $k$-polytope $F$, triangulate it into finitely many nondegenerate $k$-simplices in its geodesic plane (ordinary triangulation in the Klein model). Every simplex has the same Lorentz span $W$, the same available normal subspace, and the same chosen $B,S,u_i$. Lemma 2.9 in the primary reference, also immediate by additivity of the joined-simplex volumes and differentiation, gives $g_F=\sum g_{F_j}$. Every term has strictly negative all-ones quadratic form; so does the sum. Taking $k=1,d=4$ already provides a genuinely positive-dimensional counterexample to Conjecture 2.28, and the stronger statement holds for all $k,d$ with transverse dimension at least three. In codimension below two the original join cannot generally be nondegenerate; the disproof makes no assertion in those borderline dimensions.

## Conclusion

The point kernel is PSD exactly in dimensions 1 and 2; the six-point rational test conclusively refutes 2.27 in all $d\ge3$. More generally every convex $k$-polytope of codimension at least three gives a four-point negative Gram test, disproving 2.28 even for positive-dimensional polytopes. The proof uses the actual curvature $-1$ geometry and the source's precise fixed-edge volume-angle derivative.

The mathematical argument and primary scope passed two independent internal reviews. Native Lean verification is pending.
