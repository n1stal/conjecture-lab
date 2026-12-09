# Finster–Schiefeneder Conjectures 2.1–2.2: full finite-support phase transition for spherical causal action

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

Complete proof of the original independent finite-existence conjecture for every real τ≥1 and the full predicted discreteness phase for every τ>√2. The known timelike phase for τ≤√2 is included with elementary proof. Stronger exact replacement inside the support of any minimizing measure, and finite uniform bounds. No numerical work.

## Primary source and exact boundary

Felix Finster and Daniela Schiefeneder, *On the Support of Minimizers of Causal Variational Principles*, Archive for Rational Mechanics and Analysis 210 (2013), 321–364, arXiv:1012.1589v4 (21 May 2013; original v1 December 2010), https://arxiv.org/pdf/1012.1589. Section 2, p10–11 lines 716–745 defines weighted counting measures with m locations and nonnegative weights summing to one, and asks in **Conjecture 2.1** whether for every τ≥1 there is a global minimizing measure which is a weighted counting measure with finitely many support points m0. In the preceding paragraph, m0 is defined by plateau onset of the m-point minimum energy; it is not a prescribed numeric configuration size.

Conjecture 2.2 in the same source, PDF p11 lines752–770, separately asserts the phase transition: below τc=√2 every minimizer is completely timelike in the paper's sense, and above τc every minimizing measure is discrete with finite support. The original 2013 Corollary 5.1 already proved the timelike part (including the critical point), and Bäuml–Finster–Schiefeneder–von der Mosel 2019 arXiv:1808.09754v3 p1 lines95–108 restates the entire remaining finite-support-for-every-minimizer conjecture above √2, proving only smaller Hausdorff dimension results for τ>√3 and >√6. Sections 5–7 here prove that full remaining assertion, not just existence or a subrange.

The actual original Lagrangian is a positive τ-dependent scalar multiple of
  D_τ(x,y)=(1/4)(1+x·y)(2−τ²(1−x·y)),   L_τ=max{0,D_τ}
on the actual sphere S² of unit vectors in R³. This normalization is written explicitly in Bäuml–Finster–Schiefeneder–von der Mosel (2019), *Singular support of minimizers of the causal variational principle on the sphere*, arXiv:1808.09754v3 §1 (1.3)–(1.4), which notes the rescaling by 1/(8τ²) from the 2013 convention. Positive scalar rescaling does not change minima. We minimize the action
  E(μ)=∫∫ L_τ(x,y)dμ(x)dμ(y)
over all Borel probability measures on S².

**Theorem A (existence, original C2.1).** For every τ≥1, E admits a global minimizer supported on at most 9⌊16τ²⌋ points. More strongly, each arbitrary global minimizer μ admits such a finite replacement ν supported on supp μ, matching its feature barycenter and potential on supp μ. The support bound is not asserted sharp.

**Theorem B (full remaining original C2.2).** For every real τ>√2, the support of every minimizing Borel probability measure is finite. We prove this for the actual cutoff L, with no parameter, dimension-of-support, or measure-regularity restrictions beyond the original two-sphere setting. A crude uniform bound on every support will also follow.

## 1. Positivity of the actual kernel on any minimizing support

Because S² is compact and L is continuous, weak compactness of probability measures and continuity of the energy give a global minimizer μ. Write S=supp μ and e=E(μ). The energy is strictly positive: L(x,x)=1 in the chosen normalization; any support point has a neighborhood U with positive μ mass and L>1/2 on U×U by continuity. Since L≥0 globally, e>0.

The continuous potential F(x)=∫ L(x,y)dμ(y) satisfies F(x)≥e for all x∈S² by first variation along (1−t)μ+tδ_x as t↓0. Indeed the derivative is 2(F(x)−e). Since ∫F dμ=e, continuity and the support property imply F(x)=e for every x∈S.

We prove explicitly that all finite matrices [L(x_i,x_j)] for x_i∈S are positive semidefinite. This is also the known Corollary 3.6 in the original 2013 paper and Corollary 3.2 in the 2019 work; the following argument is included self-containedly.

Choose any finite list x_1,…,x_k∈S, real coefficients c_i, and m=Σc_i. Let μ_{i,r} be μ restricted to the radius-r open neighborhood of x_i and divided by its positive mass. Define η_r=Σ c_i μ_{i,r}−m μ. It is a signed measure of total mass zero with bounded Radon–Nikodym density relative to μ, since there are finitely many positive neighborhood masses. Thus μ+tη_r is a probability measure for all sufficiently small real t of both signs. Expanding the quadratic energy at its minimum gives Q(η_r):=∫∫ L dη_rdη_r≥0; the linear coefficient is zero (in fact F=e on supp μ). As r→0 each μ_{i,r} converges weakly to δ_{x_i}. By continuity on compact S²×S² and finite expansion of the double integrals, the limit is Q(Σ c_i δ_{x_i}−m μ)≥0. Expanding and using F(x_i)=e gives
  Σ_{i,j} c_i c_j L(x_i,x_j) − m² e ≥ 0.
Since e>0, this proves actual PSD, not merely conditional PSD, on S.

## 2. A local polynomial rank bound on the support

For unit x,y, D(x,y)>0 exactly when x·y>1−2/τ² (apart from the possible endpoint x·y=−1 at τ=1), and in particular whenever their chordal distance is strictly less than 2/τ. In that case L=D. Since
  D(x,y)=(1/4)[τ²(x·y)²+2(x·y)+(2−τ²)],
the kernel D is a combination of constant, linear, and quadratic dot-product kernels.

Explicitly, (x·y)²=tr[(xx^T)(yy^T)]=tr[(xx^T−I/3)(yy^T−I/3)]+1/3. The space of symmetric traceless real 3×3 matrices has dimension five, and the linear vectors lie in R³. Hence D factors through the nine-dimensional polynomial feature list (1,x,xx^T−I/3): it is a fixed bilinear form in these features. The bilinear form on the whole sphere need not be PSD, but any Gram matrix of D has rank at most 1+3+5=9.

Construct the Gram Hilbert space directly from the PSD restriction L|_(S×S): take the vector space of finite formal linear combinations of symbols e_x for x∈S, define symmetric bilinear form <e_x,e_y>=L(x,y), and quotient by its zero-seminorm subspace. The Cauchy–Schwarz inequality for a PSD bilinear form shows null vectors are orthogonal to every vector, so the quotient is a well-defined real inner product space. Write Φ(x) for the image of e_x. We have <Φ(x),Φ(y)>=L(x,y).

If C⊂S is contained in a chordal cap of open radius 1/τ, every pair in C is at distance <2/τ. Thus its entire Gram kernel is D, so every finite family of Φ(x), x∈C, has Gram rank at most 9. In an inner product space Gram rank equals the dimension of the span of the family; consequently the span of all Φ(C) has dimension at most 9 (otherwise choose ten independent vectors in the actual generating family). This conclusion is global in the Hilbert feature space, not just about a restriction of row functions to C, because the Gram space is built from the actual PSD kernel on all S.

## 3. An explicit finite cover and global finite rank

Set b=1/τ≤1. Choose a maximal finite b-separated set of centers on S² in the ordinary chordal metric, i.e. every two distinct centers have distance ≥b. Such a maximal finite set exists by greedy addition, since any separated family has a uniform finite cardinality bound as follows.

The open chordal caps of radius b/2 about the centers are disjoint by the triangle inequality. For 0<a≤2, the normalized Haar area of the chordal cap of radius a is a²/4: with center north pole, the condition is z>1−a²/2, and z is uniform in [−1,1]. Each radius-b/2 cap has area b²/16, so the number N of centers is at most ⌊16/b²⌋=⌊16τ²⌋. Thus greedy addition stops. Maximality means every sphere point lies at distance strictly less than b from some center (otherwise it could be added). These N open caps of radius b cover the sphere.

Each intersection C_i of S with one of these caps therefore contributes a feature span of dimension at most 9 by §2. Since they cover S, the whole Gram inner product space generated by Φ(S) has dimension r≤9N≤9⌊16τ²⌋. In particular it is already finite-dimensional and complete (no infinite-dimensional integration subtlety).

## 4. Exact atomic replacement by ordinary convex geometry

The map Φ:S→R^r (choose an orthonormal basis of the feature space) is continuous: for x,y∈S,
  ||Φ(x)−Φ(y)||²=L(x,x)+L(y,y)−2L(x,y),
which tends to zero as y→x. Thus Φ(S) is compact.

Let b_μ=∫ Φ(x)dμ(x) be its finite-dimensional expectation. The closed convex hull contains the expectation (e.g. by approximating the continuous vector map uniformly by finite-valued simple functions chosen from the compact image), and the convex hull of a compact set in finite dimensions is compact by Carathéodory's theorem. Hence b_μ∈conv Φ(S). Finite-dimensional Fubini gives
  ||b_μ||²=∫∫<Φ(x),Φ(y)> dμ(x)dμ(y)=e>0.
Moreover, for every x∈S,
  <Φ(x),b_μ>=∫L(x,y)dμ(y)=F(x)=e.
Thus Φ(S) lies in the affine hyperplane <w,b_μ>=e, of dimension at most r−1. Applying Carathéodory within this actual affine hyperplane, choose at most r points x_1,…,x_l∈S and nonnegative weights w_i with sum one such that
  b_μ=Σ_{i=1}^l w_i Φ(x_i).
Zero weights can be discarded and repeated locations merged. Define ν=Σ w_i δ_{x_i}. By the same exact bilinear identity,
  E(ν)=||Σ w_i Φ(x_i)||²=||b_μ||²=e.
Thus ν is a global minimizer, finite, inside the support of the original μ, with l≤r≤9⌊16τ²⌋.

Finally, the source's sequence of optimal energies over weighted measures with at most m support points is nonincreasing and attained (parameter space S²^m×probability simplex compact). There is at least one finite m reaching the actual global minimum by the theorem. Let m0 be the smallest such integer. Then every m<m0 has strictly larger minimum, and every m≥m0 has exactly the global minimum by adding zero weights. This is precisely the stabilization and finite weighted counting minimizer of original Conjecture 2.1 for every τ≥1.

## 5. A finite minimizing measure has only finitely many global contact points for τ>√2

Fix τ>√2 and write h=1−2/τ²∈(0,1), s=√(1−h²)>0. In this range the exact formula is
  D(x,y)=(1/4)[τ²(x·y)²+2(x·y)+(2−τ²)],
  L(x,y)=D(x,y) if x·y>h, and 0 if x·y≤h.
At x·y=−1 the polynomial is zero, but L is zero throughout a neighborhood, so the only switch of analytic formula is the small circle x·y=h. At x·y=h both formulas are zero.

Let ν=Σ_{i=1}^N w_i δ_{y_i} be any finitely supported global minimizer, with distinct y_i∈S² and w_i>0, Σw_i=1. (The existence is already proved in Theorem A.) Denote its potential F(x)=Σ_i w_i L(x,y_i) and minimum energy e>0. First variation gives F≥e on the sphere. Define its full contact set T={x∈S²:F(x)=e}; this set need not a priori equal supp ν. We prove T finite, and thus prove something stronger than finiteness of ν's own support.

Draw the N circles C_i={x∈S²:x·y_i=h}. They are genuine circles since 0<h<1. Two distinct centers cannot yield coincident circles: each circle spans its affine plane, so equal circles imply plane equality, normals equal or opposite; equal normals force equal center, while opposite normals would require h=−h, impossible. Distinct circles meet in at most two points. Let B=∪_i C_i.

At each x∉B, the active indices I={i:x·y_i>h} are constant in a neighborhood of x. On that neighborhood F is the restriction of the actual real quadratic polynomial
  Q_I(x)=Σ_{i∈I} w_i D(x,y_i)=x^T M_I x+b_I·x+c_I,
  M_I=(τ²/4)Σ_{i∈I}w_i y_i y_i^T,   b_I=(1/2)Σ_{i∈I}w_i y_i,   c_I=((2−τ²)/4)Σ_{i∈I}w_i.
If x∈T, the active subset is nonempty since otherwise F(x)=0<e. Since all active inner products exceed h>0, we have b_I·x>0.

### 5.1 Every contact off the circles is a nondegenerate critical point

We give the exact elementary Hessian argument also underlying Lemma 5.3 of Bäuml et al. 2019. Let x be a local minimum on S² of Q(x)=x^T M x+b·x+c for symmetric M, with b·x>0. Its tangential gradient is zero and its constrained Hessian is PSD. Suppose that Hessian has a null direction u, a unit vector perpendicular to x. Parameterize a smooth great-circle arc by
  x(z)=√(1−z²) x+z u, |z|<1.
Put A=x^T M x, B=x^T M u, C=u^T M u, b_0=b·x>0, b_1=b·u. The exact expression is
  Q(x(z))=A(1−z²)+2Bz√(1−z²)+Cz²+b_0√(1−z²)+b_1 z+c.
Its linear coefficient at z=0 is 2B+b_1, zero by criticality. The quadratic coefficient C−A−b_0/2 is zero by the null Hessian assumption. Using the expansion √(1−z²)=1−z²/2−z⁴/8+O(z⁶), the cubic term is −B z³ and the quartic term is −b_0 z⁴/8. If B≠0, one sign of sufficiently small z decreases Q, contradicting a local minimum. If B=0, the strictly negative quartic term contradicts a minimum for either sign. Thus every constrained Hessian at such a local minimum is positive definite.

For any fixed real symmetric 3×3 M and real vector b, there are finitely many nondegenerate critical points of Q on S². For completeness diagonalize M orthogonally with eigenvalues μ_1,μ_2,μ_3 counting repetition. A constrained critical point solves 2Mx+b=2λx for some real λ. If λ is not an eigenvalue, then x_i=b_i/(2(λ−μ_i)); the unit-norm equation
  Σ_i b_i²/[4(λ−μ_i)²]=1
becomes, upon clearing the denominators, a nonzero polynomial equation of degree at most six (the degree-six leading term from the right cannot cancel with terms of degree at most four). Thus finitely many λ and at most one x for each. If λ equals an eigenvalue μ, then b must have zero component in its eigenspace E_μ, and the complementary coordinates of x are fixed. The E_μ component lies on a sphere of fixed nonnegative radius, or no solution exists if the squared radius is negative. If radius zero there is at most one point; if dim E_μ=1 there are at most two. If radius positive and dim E_μ≥2, the critical family has a tangent direction u∈E_μ∩x^⊥ nonzero, along which the constrained Hessian quadratic form 2u^T(M−λI)u vanishes. Such points are degenerate and not counted. In all cases there are at most 12 nondegenerate critical points (six non-eigenvalue roots plus at most two per distinct eigenvalue).

Each off-circle contact is therefore one of finitely many nondegenerate critical points for its active subset I. There are at most 2^N subsets. Consequently T\B is finite. This reasoning does not depend on a cell-closure or a uniform separation assumption; contacts may approach the circles but cannot evade the finite polynomial list.

### 5.2 Every light-cone circle has finitely many contact points

Fix q=y_i and the circle C={x:x·q=h}. Remove its finitely many intersections with the other circles. Its remaining connected components are finitely many open arcs (or the whole circle if there are no intersections). On each such component the active subset is fixed, since all other continuous signs x·y_j−h are nonzero there; the atom q itself contributes L=0 identically on C. Consider a component containing a contact x_0. Its active subset I is nonempty because F(x_0)=e>0.

Write u=(x_0−h q)/s, and choose a unit v perpendicular to q and u. Then the entire circle has the parameterization
  x(φ)=h q+s(u cosφ+v sinφ),
with x(0)=x_0. For an active atom y=y_j, let z=q·y. We have
  t=x_0·y>h,   s(u·y)=t−h z>h(1−z)≥0.
Thus u·y>0. There is a stronger exact lower bound on z. Decompose q=h x_0+s w for a unit w perpendicular to x_0, and y=t x_0+y_⊥ with ||y_⊥||=√(1−t²). By Cauchy–Schwarz,
  z=q·y≥h t−s√(1−t²)>h²−s²=2h²−1.
The strict inequality uses 0<h<t≤1 and s>0: ht>h² while √(1−t²)<s (also valid when t=1).

Now D(x(φ),y) is a trigonometric polynomial of degree at most two in φ. Its first cosine harmonic coefficient, directly expanding the square and the linear term in D, is
  (s/2)(u·y)(1+τ² h z).
Because τ²=2/(1−h), the strict z bound gives
  1+τ² h z > 1+τ² h(2h²−1)
            = (4h³−3h+1)/(1−h)
            = (h+1)(2h−1)²/(1−h) ≥ 0.
This is valid even at h=1/2, where the last expression is zero but the preceding inequality remains strict because the atom is active (not lightlike). Thus the first cosine harmonic coefficient is strictly positive for each active y.

Consequently the trigonometric polynomial
  Q(φ)=Σ_{j∈I} w_j D(x(φ),y_j)
has strictly positive first cosine coefficient (all weights positive, I nonempty), and is nonconstant. On our fixed active arc it equals the actual F(x(φ)); although outside the arc the polynomial need not equal F, every contact on the arc is a root of Q(φ)−e. A nonzero trigonometric polynomial of degree at most two has at most four distinct zeros modulo a full period: multiply it by exp(2iφ) and substitute ζ=exp(iφ) to obtain a nonzero complex polynomial of degree at most four. Thus each such component contains at most four contacts. Components with no contact contribute zero. The removed pairwise intersection points are finite, and there are finitely many circles. Hence T∩B is finite.

Combining §§5.1–5.2 proves the entire global contact set T finite for every finitely supported minimizer ν whenever τ>√2. An optional crude uniform bound, immediate from the proof, is
  |T|≤12·2^N + 4N max(1,2(N−1)) + N(N−1).
Indeed at most 12 off-circle candidates per active subset, at most max(1,2(N−1)) components per circle, at most four roots per component, and at most two intersection points per unordered pair of circles. This bound is not sharp.

## 6. Every minimizer has finite support above √2 (original C2.2 high phase)

Let μ be an arbitrary global minimizing Borel probability on S² for τ>√2, with compact support S. Use Theorem A to choose a finite minimizing replacement ν supported in S with exactly the same Gram feature barycenter b_μ as μ. Then for every x∈S, since all points of ν belong to S and the Gram feature map represents the actual L on S,
  F_ν(x)=∫L(x,y)dν(y)=<Φ(x),b_μ>=F_μ(x)=e.
The finite ν is itself a global minimizer; hence F_ν≥e everywhere. Therefore S is a subset of its global contact set T. By §5 this T is finite. This proves finite support of μ, with no assumption of atoms, analytic support, scaling, or generic τ. Combining with the support-size bound N≤9⌊16τ²⌋ from Theorem A gives an explicit (very crude) uniform finite bound on ALL minimizing supports. This resolves the full remaining high-phase assertion of original C2.2, and the exact conjecture restated in Bäuml et al. 2019 §1.

## 7. The known low phase, included for completeness

The claim that every minimizer is completely/generically timelike below √2 was already proved by Finster–Schiefeneder's Corollary 5.1 (also at the endpoint). Here is an independent elementary derivation in the same normalization. For τ∈[1,√2], L≥D pointwise. If μ is any spherical law, write b=∫x dμ(x), M=∫xx^T dμ(x). Then tr M=1 and M symmetric PSD, so tr(M²)≥1/3. Expanding D gives
  E_L(μ)≥E_D(μ)=(1/4)[2−τ²+2||b||²+τ² tr(M²)]≥1/2−τ²/6.
The uniform probability on the six vertices ±e_1,±e_2,±e_3 has b=0, M=I/3 and supports only inner products −1,0,1. For these inner products D≥0 when τ≤√2 (the values at −1 and at the threshold can be zero), so L=D and the lower bound is attained. Every global minimizer must therefore attain equality in both displayed inequalities, giving b=0, M=I/3 and ∫∫(L−D)dμdμ=0. Since L−D is nonnegative continuous, the support property implies L=D on every pair in supp μ. This is precisely the completely timelike pair condition in the source (allowing lightlike zero contacts); moreover the D-potential is constant on the whole sphere by the moment conditions, so the source's generically timelike property also holds.

Thus the original phase-transition assertions are all accounted for: known timelike phase τ≤√2 plus new exact finite-support phase at every τ>√2, and existence of a finite global minimizer for all τ≥1. We make no claim about uniqueness, exact optimizer configurations, or that every minimizing measure is finite at the endpoint.

## Related prior / novelty and limitations

The PSD support lemma is standard and already appears in the original 2013 (Corollary 3.6) and 2019 causal variational papers (Corollary 3.2); the known harmonic decomposition of D has rank≤9. The finite-support existence conclusion combines those facts with the elementary local PSD rank argument and compact cap cover, then exact Carathéodory replacement. The 2019 Lemma 5.3 supplies the spirit of the quartic interior-local-minimum argument, credited explicitly; the new bridge is the finite replacement's exact global contact set and the strict first-harmonic obstruction on every light-cone circle. We do not claim the individual standard ingredients are new.

The 2019 Bäuml et al. paper explicitly leaves the every-minimizer finite question open and proves support on finitely many analytic curves for τ>√3 and Hausdorff dimension≤6/7, total disconnectedness for τ>√6. The 2022 Bilyk et al. *Optimal measures for p-frame energies on spheres*, arXiv:1908.00885 §8.2 p31 lines2816–2837, explicitly records both the existence conjecture (τ≥1) and the every-minimizer conjecture (τ>√2), only proving special parameter cases there. Their 2021 *Energy on spheres and discreteness of minimizing measures*, arXiv:1908.10354 p2 lines155–167, likewise explicitly records both. The current original CFS authors' research page https://causal-fermion-system.com/research/research_projects2/ still presents the stronger every-minimizer question above √2 as a research problem and describes only partial singular-support results.

Recent Josiah Park arXiv:2609.32973 and 2610.40475 analyze finite-rank restrictions and finite replacements for rational correlation power kernels; primary PDFs show no causal-variational treatment. The present argument covers the actual max(0,D) cutoff and arbitrary real τ. Exact source/conjecture wording, title, local-finite-rank/Carathéodory/discrete-minimizer and recent author searches, indexed Conjectures.io, Palomar, Hexagon, aiXiv, TrureTuring, Left to Solve, ProofAtlas, and full December LAIF catalogue arXiv:2612.01141v1 (no Finster or original arXiv identifier hit) found no prior full solution. Priority remains provisional. No machine compilation, publication or outreach.

The theorem concerns the actual compact spherical model only. It does not assert discreteness of all general causal fermion systems, does not identify the minimizing configurations at every parameter, and does not infer physical spacetime discreteness. It addresses the exact original spherical C2.1 and the full C2.2 high-phase conjecture.

