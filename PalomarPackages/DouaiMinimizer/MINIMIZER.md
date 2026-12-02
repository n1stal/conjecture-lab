# The Sylvester simplex minimizes the variance excess in every dimension at least four

**Jaime Nistal, with Codex**
December 2, 2026

We prove the exact minimizer assertion in [Antoine Douai, *On the lower bounds of the variance of a reflexive polytope*, Conjecture 3.12(2)](https://arxiv.org/html/2611.41076v1#S3) (arXiv:2611.41076v1, 30 November 2026). The theorem applies to every full-dimensional reflexive lattice polytope, including nonsimplices. Douai also appended a qualitative observation about variance excess being close to the minimum for large volume; that observation has no stated quantitative threshold and is not claimed as a separate theorem here.

The all-polytope minimization theorem has passed Lean checking using only the standard axioms. It has not undergone human peer review. The identification of the explicit extremizer with the maximal-volume reflexive polytope uses the published theorem of Balletti, Kasprzyk and Nill, not a new volume-classification claim.

## Notation and target

Set K_0=1, K_{j+1}=K_j(K_j+1), s_j=K_j+1, t_j=1/s_j. Set
T_k=∑_{i<k}t_i²−1/K_k².
The telescoping identities are ∑_{i<k}t_i=1−1/K_k and ∏_{i<k}t_i=1/K_k. Our indexing begins at zero, so s_0=2, s_1=3, s_2=7, s_3=43, and so on.

For a reflexive lattice polytope P of dimension n write

\[
\sum_{j\ge0}|jP\cap\mathbb Z^n|z^j=\frac{\sum_{i=0}^n h_i^*(P)z^i}{(1-z)^{n+1}},\qquad
r(P)=\frac{\sum_i h_i^*(P)(i-n/2)^2}{\sum_i h_i^*(P)}-\frac n{12}.
\]

**Theorem.** For every n≥4,

\[
r(P)\ge\frac{1-T_{n-1}}{12}=\frac{1-\sum_{i<n-1}t_i^2+K_{n-1}^{-2}}{12}.
\]

Equality is attained by the explicitly specified Sylvester intercept simplex below. Douai's values 13/252 and 31/602 in dimensions four and five are therefore the exact minima, not merely computed values of the candidate.

Write the primitive integral facet normals of P as u, their normalized facet masses as a_u≥0, ∑a_u=1, ∑a_u u=0. Let V=n! vol(P). Let M be the normalized support-height Hessian matrix, with M·1=a, C=aaᵀ−M positive semidefinite by Brunn–Minkowski. For distinct normals M_uv≥0, and M_uv=0 unless the facets meet in a ridge. In the latter case it is the normalized integral ridge volume divided by V times the lattice length ℓ_uv of the dual edge; thus M_uv≥1/(Vℓ_uv). The length is the gcd of coordinate differences. By the Batyrev–Schaller identity, 12r(P)=∑_{u≠v} M_uv ℓ_uv². The definitions follow from support-height derivatives: for F(h)=n! vol({x:u·x≤h_u for all u}), put a_u=∂_uF(1)/(nV) and M_uv=∂_u∂_vF(1)/(n(n−1)V). Translation invariance gives balance and homogeneity gives the row sums. The mixed derivative at an incident pair is obtained in a saturated lattice coordinate chart (s,t,z) in which the two primitive forms are s and s−ℓt, so changing to the two support heights contributes Jacobian 1/ℓ and gives the normalized ridge volume. Nonincident pairs have zero mixed derivative. Brunn–Minkowski says F^{1/n} is concave, giving C positive semidefinite. The Ehrhart variance identity and these geometric facts are all established in the accompanying Lean development; see the companion PROOF.md for their full derivation. They are not assumptions in the selected final theorem.

## Combined residue and ridge bound

Group normal vectors by their coordinates mod 2. Define κ(b) on a nonnegative mass vector b by summing over residue classes R the square of max(0, 2 max_{u∈R} b_u−∑_{u∈R} b_u). This is convex, since each unsquared nonnegative max is convex and squaring is convex nondecreasing on nonnegative arguments. Also κ(b)≤∑b_u², and if two distinct normals u,v have the same residue then κ(b)≤∑b_u²−2b_u b_v.

Choose unit vectors e_u so that different residue classes lie in mutually orthogonal subspaces and the norm of ∑_{u∈R}b_u e_u equals the nonnegative residual of its class. This is possible by the elementary polygon inequality (or collinear choice if the largest mass dominates). Testing C against the coordinate component vectors of these e_u gives ∑M_uv⟨e_u,e_v⟩≤κ(a). Since off-diagonal M_uv≥0, this implies ∑M_uu−∑_{u≠v, same residue}M_uv≤κ(a). Define the nonnegative discounted edge surplus
D' = ∑_{u≠v} M_uv(ℓ_uv²−1−1_{same residue}),
where terms with M_uv=0 are zero. Distinct normals share a residue iff ℓ_uv is even. Then 12r(P)≥1−κ(a)+D'.

The balanced nonnegative unit mass polytope is a convex hull of its extreme points. Each extreme point is supported on an affinely independent circuit of positive normals, containing 0 as a positive convex combination: otherwise an affine dependence on its positive support gives a nonzero zero-sum balanced perturbation, and small perturbations in both directions preserve nonnegativity, contradicting extremality. Hence to prove κ(a)≤T_{n−1}+D' it suffices by convexity to prove the same for every such circuit b. Note that D' belongs to the fixed whole polytope P; this is why the *combined* residue and ridge estimate is essential.

## High-circuit arithmetic

Write k=n−1≥3, H=K_k, L=K_{k−1}≥6, s=L+1, so H=Ls. For a sorted positive balanced affinely independent circuit with d+1 weights b_0≥…≥b_d>0, d≤n, we can assume κ(b)>T_k. In particular ∑b_i²>T_k.

The strict rounding law holds: for m_i nonnegative integers summing M, if (M+1)b_i>m_i for every i then m_i=M b_i. Indeed c_i=(M+1)b_i−m_i are strictly positive and sum 1; their positive weighted sum of the integral u_i is the lattice point −∑m_i u_i. Since each primal vertex obeys u_i·v≤1, a nonzero such lattice point could only be supporting if every u_i·v=1, contrary to the balance. Strict separation of every nonzero integral vector by actual primal vertices completes the argument. Thus the lattice point is zero, and affine independence identifies the weights.

The previously formalized finite-threshold rounding induction (MonotoneCut/MonotoneRigidity) gives: if d<k, the circuit is exactly the greedy list (t_0,…,t_{d−1},1/K_d); if d≥k, then b_i≤t_i for every i<k. Briefly b_0≤1/2 by rounding. At a prefix length j, a failure of (K_j+1)b_i>K_j t_i for i<j would force squared mass ≤T_{j+1} by quantitative majorization against the greedy prefix padded with remaining mass 1/K_j and zeros. For j=1, it makes all masses ≤1/3, giving square sum ≤1/3=T_2. For j≥2 put A=K_{j−1}, B=K_j=A(A+1), and let p be the padded greedy vector (t_0,…,t_{j−1},1/B,0,…). Sorted b is majorized by p, since its first j head coordinates are no greater and every later prefix of p sums to 1. The exact Abel-summation identity for the square deficit is

\[
\sum p_i^2-\sum b_i^2=\sum_{l<d}\Bigl(\sum_{i\le l}(p_i-b_i)\Bigr)(p_l+b_l-p_{l+1}-b_{l+1}).
\]

All summands are nonnegative. A failure at some i<j gives a prefix deficit at least t_i/(B+1)≥1/[(A+1)(B+1)]. The adjacent drop of p at that index is at least (A−1)/B: the final head-to-tail drop equals this, and all earlier head drops are no smaller. For j=2 this is immediate from t_0=1/2, t_1=1/3; for j≥3, A≥6, the first drop is 1/6≥1/A, and for i≥1 each earlier drop exceeds 1/K_{i+1}≥1/A because t_i≥2/K_{i+1} and t_{i+1}<1/K_{i+1}. Thus the square loss is at least (A−1)/(B(A+1)(B+1)), which is ≥2/(B²(B+1)) since A(A−1)≥2. On the other hand the padded square sum minus T_{j+1} is exactly

\[
B^{-2}-(B+1)^{-2}+[B(B+1)]^{-2}=\frac{2}{B^2(B+1)}.
\]

So failure contradicts high square mass whenever j<k. When there is no failure, if b_j>t_j apply rounding with integers K_j/s_i on i<j, 1 at j and 0 thereafter. This forces exact greedy weights, impossible if j<d because all later weights are positive. For d<k the final weight must exceed t_d by the total sum, hence greedy.

For d<k the greedy balance has u_0≡u_d (mod 2): K_d/s_0 is odd, all other head coefficients are even, and the final coefficient is 1. Subtracting 2t_0/K_d=1/K_d from the squared sum yields κ(b)≤T_d≤T_k, contradiction.

For d≥k let D=∑_{i<k}(t_i−b_i)≥0 and R=1−∑_{i<k}b_i=1/H+D. Quantitative majorization by the padded (k−1)-greedy prefix gives
R/L ≤ ∑_{i<k−1}t_i²+1/L²−∑b_i²
< 1/L²−1/(L+1)²+1/H²=2/(LH).
Thus R<2/H and D<1/H. The head square loss B=∑_{i<k}(t_i²−b_i²) is ≥(2/s−D)D because every t_i≥1/s, δ_i=t_i−b_i≤D, and ∑δ_i=D. The tail squared mass is ≤R². High square mass gives B<R²+1/H². Rearranging yields ((L−1)/H−D)D<1/H², therefore D<1/[H(L−2)]. Since H+2≤2L(L−2) for L≥6, δ_i≤D<2t_i/(H+2). In particular (H+2)b_i>H t_i.

If d=k+1, write x=b_k≥y=b_{k+1}>0, R=x+y. Then:
1. ∑b_i²−T_k≤2/H²: R≤1/s, so R²−(2/s−D)D=1/H²+2D(R−1/s)≤1/H².
2. If D≥x/s, then B≥xR≥x²+y², giving ∑b_i²−T_k≤1/H². Indeed 2/s−D≥sR follows from (L+2)D≤(L−1)/H using D<1/[H(L−2)].
3. D<2x/s. Otherwise B≥(2/s−D)2x/s≥x(R+2/H)≥x²+y²+1/H², contradicting high. The middle inequality follows from (L−3)(L−2)≥L+3, true for L≥6, and the bound on D.
4. The product of the largest k+1 weights is ≥1/(2H²): first R≤b_i for every head index i<k, by (H+2)b_i>H t_i≥L, R<2/H, H≥42. Transferring the deficits from the head to the residual increases the product, in the precise direction (1/H)∏t_i≤R∏b_i: for each transfer, (r+δ)(t−δ)≥rt when the updated head t−δ≥r. Then x≥R/2, ∏t_i=1/H. To see the volume estimate explicitly, omit the last normal from the circuit. The first n=k+1 normal rows form an invertible integral n×n matrix, since a dependence could be converted to an affine dependence by subtracting its coefficient sum times the balanced positive coefficients. Its determinant has absolute value at least one. Apply the affine map v↦(b_i(1−u_i·v))_{0≤i≤k}. Every coordinate is nonnegative for v∈P and their sum is at most 1 by balance and the omitted tail inequality. Thus this map sends P into the standard simplex of normalized volume one, and its absolute Jacobian is at least ∏_{i≤k}b_i. Consequently V≤1/(∏_{i≤k}b_i)≤2H².

## The lattice slack shell and all tips

For any actual primal lattice vertex v put z_i=1−u_i·v, nonnegative integers. The weighted balance gives ∑b_i z_i=1. Consequently A=∑_{i<k}(H/s_i)z_i < H+2 (strict from (H+2)b_i>Ht_i except when all relevant slacks vanish, then A=0).

The Sylvester coefficients c_i=H/s_i satisfy c_i≡−1 mod s_i and c_j≡0 mod s_i for j≠i, by the telescoping identity and pairwise coprimality. If A=H+1 then all z_i≡−1 mod s_i, so A≥∑ c_i(s_i−1)=(k−1)H+1>H+1, contradiction. Therefore A≤H. For r=H−A>0, each z_i<s_i and z_i≡r mod s_i, so z_i≤r. For A=H the only nonzero pattern is one corner z_i=s_i and all other head slacks zero (divisibility + weighted sum).

Every head corner pattern actually occurs among vertices. For any i<k, the integral vector −∑_{j<k}c_j u_j−u_i is nonzero: if zero, normalizing its coefficients by H gives a second balanced affine combination with coefficient zero on at least one positive tail, contradicting affine independence. Strict separation gives a primal lattice vertex v with positive dot product against this vector. At this vertex A+z_i>H (since ∑c_j=H−1). This is impossible if r>0 by z_i≤r; hence it is exactly the corner i.

Define the integer normal U*=−∑c_i u_i and projection forms λ_i=(U*−u_i)/s_i. The CRT congruences show these forms are integral componentwise. At every vertex U*·v=1−r, so it supports P, and λ_i·v=(z_i−r)/s_i. The λ_i give the Kronecker coordinate family on the head tips and are nonpositive at every noncorner vertex. In particular any choice of k head tips is linearly independent. If one tip has two distinct lattice lifts, that extra vertex gives k+1 independent points: apply λ_i to any linear relation to reduce to the difference of the two lifts, which is nonzero.

## Codimension one circuit d=k

At every ith tip let q_i be its sole tail slack. Then R q_i=s_i(t_i−b_i). From D<1/[H(L−2)] and R=1/H+D, the right side is <2R, since s_i≤L+1; for i<k−1 it is <R because 2s_i≤L. Thus q_i=0 for earlier i, with q_{k−1}=0 or 1. If zero then all head weights are greedy and R=1/H, excluded by the greedy parity collision. Otherwise D=R/(L+1) and R=1/L², b_{k−1}=(L−1)/L². All earlier head weights are exact t_i. Multiply balance by L²: earlier coefficients L²/s_i are even since L even and s_i divides L, and last two coefficients are L−1 and 1, both odd. Thus u_{k−1}≡u_k mod2. Their squared contribution after residue cancellation is (L−2)²/L⁴, at most (L−1)/(L²(L+1))=1/(L+1)²−1/H², since (L−2)²(L+1)≤(L−1)L². Therefore κ(b)≤T_k, contradiction. This completes elimination of all lower-dimensional dangerous circuits.

## Full circuit d=k+1: doubled tip case

Let x,y be its two tail masses. At any ith tip, x z_a+y z_b=s_i(t_i−b_i), hence x z_a≤s_i D<2x by the high bound D<2x/s. For i<k−1, 2s_i≤L<L+1 implies z_a=0. Thus every large-tail slack is 0 or 1, zero at earlier tips.

The first k+1 original normals u_0,…,u_k are linearly independent: omitting the last normal from a positive balanced affinely independent circuit leaves independent rows (a dependence could be turned into an affine dependence by subtracting its total times the balanced coefficients). Consequently two lattice lifts of a fixed tip with the same large-tail slack are identical, since their dot products against those k+1 normals coincide. So multiple lifts can occur only at the last tip i=k−1, in which case two distinct lifts have large-tail slacks 0 and 1. Choose all k tips plus the additional lift. The k+1=n resulting lattice vertices are linearly independent and tight for U*, proving U* is an actual facet normal. Precisely, the common tight hyperplane has dimension n−1; if U* is in the polar convex hull of actual facet normals, each positively weighted facet normal in its representation must agree on all n independent points, hence equal U*.

For i=0,1 (both different from k−1), the n−1 points excluding tip i are simultaneously tight for U* and original u_i, so the facets meet in an actual ridge of normalized volume ≥1. The lattice lengths are positive multiples of s_i since U*−u_i=s_i λ_i, hence at least 2 and 3 respectively. Each unordered ridge contributes to D' at least 2(ℓ−2/ℓ)/V. Thus these two contribute together ≥20/(3V)≥10/(3H²)>2/H²≥κ(b)−T_k, as required.

## Full circuit d=k+1: unique tip case

Choose each tip v_i (unique lattice point in projected corner). Let q_a,i and q_b,i be its two tail slacks, and correct the tail normals integrally by
A'=u_k+∑q_a,i λ_i, B'=u_{k+1}+∑q_b,i λ_i.
Both still support P: on each tip both evaluate to 1; on any noncorner the λ_i are nonpositive, so old support is maintained. All common-tip supporting normals lie on an affine line, since the k tips are independent in n=k+1 dimensions. The common-tip polar face is the convex hull of actual facet normals tight on the tips, because any polar convex representation of a point evaluating 1 forces each positively weighted vertex to evaluate 1. Choose its true endpoints U,W enclosing A',B'. They are actual facet normals.

The tip slack equations and original balance give
(1+HD)∑_{i<k}t_i u_i + x A' + y B'=0,
since ∑δ_i s_i λ_i=D U*−∑δ_i u_i. Hence U*=(x A'+y B')/(x+y), strictly between A' and B': A'≠U* because A'−u_k lies in the real linear span of head normals, while the first k+1 original rows are independent. Likewise A',B' distinct. Thus U,W enclose three distinct integral points and ℓ(U,W)≥2. Their facets are incident along a ridge containing all k independent tips, so its normalized volume ≥1.

If ℓ≥3, the single unordered pair contributes D'≥2(ℓ−2/ℓ)/V≥7/(3H²)>2/H², which dominates κ(b)−T_k.

If ℓ=2, the edge has exactly three lattice points: endpoints and midpoint. Therefore A',B' must be its endpoints and U* its midpoint, so x=y. The ridge contributes D'≥2(2−2/2)/V≥1/H². If some q_a,i or q_b,i positive, the tip slack equation yields s_i δ_i ≥ x, hence D≥x/s and ∑b_i²−T_k≤1/H² by high-tail arithmetic. Otherwise every q_a,i=q_b,i=0, every δ_i=0, and A',B' are the original tail normals. Their congruence mod2 gives κ(b)≤∑_{i<k}t_i²+(x−y)²=∑_{i<k}t_i², so κ(b)−T_k≤1/H² again.

All circuits satisfy κ(b)≤T_k+D'. Combining with convexity and the combined residue/ridge bound proves 12r(P)≥1−T_k.

## Equality and identification of the maximal-volume polytope

For k=n−1 put H=K_k and take n intercepts d_1,…,d_n=s_0,…,s_{k−1},2H. The desired simplex is

\[
P_{\mathrm{Syl}}=\operatorname{conv}(0,d_1e_1,\ldots,d_ne_n)-\mathbf1.
\]

Since ∑1/d_i=1−1/(2H), its facet normals after translation are the lower normals −e_i and the single upper normal U with coordinates U_i=2H/d_i. These are integral and primitive; the origin is strictly inside, so the simplex is reflexive. Its normalized volume is ∏d_i=2H². The supporting hyperplane perturbations of an intercept simplex change its volume by the nth power of the linear combination of supports with weights a_i=1/d_i for the lower normals and a_U=1/(2H). Thus M_{ij}=a_i a_j, by twice differentiating. The two final masses are both 1/(2H). Every pair of distinct facet normals has lattice length one except the pair consisting of the upper normal and the last lower normal, whose length is two (all earlier upper coordinates are even and the last is one).

The actual ridge identity therefore gives

\[
12r(P_{\mathrm{Syl}})=1-\sum_{i<k}t_i^2-\frac{2}{4H^2}+2\frac{4-1}{4H^2}=1-T_k.
\]

It is exactly the claimed extremizer. Balletti, Kasprzyk and Nill, [*On the maximum dual volume of a canonical Fano polytope*](https://arxiv.org/abs/1611.02455), Corollary 1.2 (Forum of Mathematics, Sigma 10, 2022), identify the maximal normalized-volume reflexive polytope in dimension n≥4, up to lattice equivalence, with the Sylvester simplex (the polar of the reduced simplex with weights 1,1,2H/s_{k−1},…,2H/s_0). Douai recalls that theorem in §3.4 of his paper. Our explicit Lean minimizer matches this simplex. This proves the precisely formulated equality r_n=r_{P_max} in Conjecture 3.12(2). The identification of P_max is credited to the published volume-classification theorem; we do not claim a standalone formalization of that classification. The intercept family also appears in the earlier maximal-volume simplex results of Averkov, Krümpelmann and Nill.

## Formal verification and dependence on prior work

The new all-polytope minimizer is exposed in Lean as `DouaiSharp.sylvesterPoly_global_minimum` and `DouaiSharp.sylvesterPoly_isLeast` in `GlobalMinimizer.lean`, with the exact Ehrhart-series-defined variance excess. The proof first deletes redundant inequalities (preserving the polytope and its Ehrhart numerator) and reindexes coordinates, then applies the combined residue and actual ridge argument just given. The high-circuit shell and case split are implemented in `NearGreedyShell`, `ActualShell`, `DangerousFull`, `TipClassifier`, `VerticalRidges`, `UniqueTipBridge`, `DoubleTipCase`, `ShellScore`, `AllRidgesFromScores` and dependencies. The selected theorems have passed Lean with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

This is a mathematical proof accompanied by a full Lean development, not a claim of independent human refereeing or a reproof of the maximal-volume classification. The main earlier mathematical ingredients are the Ehrhart variance/ridge identity (Batyrev–Schaller and Douai's variance framework), Brunn–Minkowski, the Sylvester-sequence identities, and the Balletti–Kasprzyk–Nill volume classification. The Brunn–Minkowski formalization uses Ho's independently developed Lean isoperimetric-inequality project, adapted to the pinned Mathlib release with its original license. The new contribution is the parity-residual estimate combined with the actual lattice-ridge surplus and the arithmetic-geometric classification of all dangerous near-greedy circuits.

### References

1. Antoine Douai, *On the lower bounds of the variance of a reflexive polytope*, arXiv:2611.41076v1 (2026), §3.3 Conjecture 3.12 and §3.4.
2. Gabriele Balletti, Alexander M. Kasprzyk, Benjamin Nill, *On the maximum dual volume of a canonical Fano polytope*, Forum of Mathematics, Sigma 10 (2022), Corollary 1.2.
3. Victor Batyrev and Karin Schaller, [*Stringy Chern classes of singular toric varieties and their applications*](https://arxiv.org/abs/1607.04135), Communications in Number Theory and Physics 11 (2017), 1–40.
4. Gennadiy Averkov, Jan Krümpelmann and Benjamin Nill, [*Largest integral simplices with one interior integral point: Solution of Hensley's conjecture and related results*](https://arxiv.org/abs/1309.7967).
