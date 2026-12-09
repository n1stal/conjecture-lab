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

---

## Quantitative contact bound and critical octahedron

Let N be the number of distinct atoms of the exact finite replacement ν (N≤9⌊16τ²⌋). For τ>√2 the N distinct small circles C_i form a finite embedded graph on S² after introducing one artificial vertex on each circle that has no intersections with the others; all genuine crossings or tangencies are vertices. The graph vertices V count ≤2·binomial(N,2)+N=N², edges E count ≤N·max(1,2(N−1)) since each circle meets others in at most 2(N−1) distinct points and arcs between consecutive points are graph edges; an untouched circle with dummy vertex contributes one loop. Distinct circles have no coinciding arcs. The graph has c connected components, each containing a vertex (by dummy convention), so c≤V. Euler's relation for a finite graph embedded in S², F=E−V+c+1 (F components of the complement), yields F≤E+1. Each open face has fixed active set, and the previously proved nondegenerate critical count gives ≤12 contact points in that face. Each open graph edge has fixed active set on its circle, yielding ≤4 contacts via the strict first harmonic argument. The vertices contribute ≤V. Thus total contacts ≤12F+4E+V≤16E+12+V≤33N²+12 (for N≥2 use E≤2N(N−1), for N=1 E=V=1 gives ≤29). In particular every minimizing support has at most 33(9⌊16τ²⌋)²+12 points = O(τ⁴). Same exact model, no new conjecture count. Standard Euler relation can also be proved by contracting a spanning tree in each component. This refinement is separate from the frozen main proof's crude exponential bound and awaiting parent acceptance/audit.

Optional exact threshold uniqueness. At τ=√2, the low-phase equality proof in combined manuscript §7 gives ∫x dμ=0, ∫xx^T dμ=I/3, and L=D on the actual support S×S. The polynomial D(t)=(1/2)t(t+1) is negative exactly for −1<t<0; therefore any support pair has dot product either −1 or ≥0. Fix x∈S. Since x is a support point, every sufficiently small cap about x has positive mass and x·y>1/2 there, so ∫_{x·y≥0} x·y dμ(y)>0. But the total ∫x·y dμ(y)=0 by balance. Its only possible negative contribution is y=−x (the unit sphere equality for dot −1), so μ({−x})>0 and −x∈S. Thus S is antipodal. If y∈S, y≠±x, its dot products with both x and −x cannot be −1 and must both be ≥0, hence x·y=0. Therefore selecting one representative from each antipodal pair gives a mutually orthogonal set, with at most three pairs. Isotropy M=I/3 forces span R³, so exactly three orthogonal pairs. Their combined masses are each 1/3 from isotropy in each direction; balance forces equal masses of the two members in each pair, hence 1/6 each. Consequently at the critical parameter τ=√2 all minimizers are exactly uniform octahedra up to rotations. Existing existence of octahedral minimizer is known from Finster–Schiefeneder Cor5.1 example and Bilyk et al arXiv1908.00885 Prop8.2; no novelty claimed for existence. This uniqueness argument follows elementary equality conditions, may have appeared informally before, and should be framed as a proof detail of the same phase-transition theorem, not separate conjecture count. The original C2.2 does not require the critical parameter, so both main conclusions stand independently.

---

## Sharp all-minimizers-discrete threshold below the timelike boundary

This refinement concerns the same compact spherical model. This sharpens the mathematical picture of their phase-transition language: the generically timelike boundary in the original sense is τ_c=√2, but the threshold above which **every** minimizer has finite support is earlier, τ_0=√(3/2). The literal original Conjecture 2.2 only asserts timelike separation below τ_c and finite supports above it, both true. The following stronger assertion should not be described as a disproof of the literal C2.2.

### Theorem

For the normalized actual Lagrangian L_τ=max(0,D_τ) on S², D_τ(t)=(1/4)[τ² t²+2t+2−τ²], τ≥1:

1. If 1≤τ<√(3/2), there exists an absolutely continuous global minimizing probability measure whose support has nonempty interior.
2. At τ=√(3/2), all minimizers are finite, and up to orthogonal rotations are exactly either the uniform octahedral law or convex mixtures of a uniform regular tetrahedron law and the uniform law on its antipodal tetrahedron (mixture parameter θ∈[0,1]).
3. If √(3/2)<τ≤√2, all minimizers are exactly uniform octahedral laws, up to rotation.
4. For τ>√2 all minimizers have finite support by the already proved high-phase theorem.

Hence τ_0 is the sharp threshold for the property that every minimizer is finitely supported. This does not assert uniqueness or exact optimizers for τ>√2. No physical spacetime inference.

### 1. Actual low-phase equality conditions

For τ∈[1,√2], the main combined manuscript §7 proves from L≥D and the moment bound that the global minimum value is e=1/2−τ²/6 in this normalization. A spherical Borel probability μ is a minimizer if and only if its mean is zero, its second moment matrix is I/3, and L=D on its actual support S×S. Necessity follows from equality in
  E_L(μ)≥(1/4)[2−τ²+2||∫x dμ||²+τ² tr((∫xx^T dμ)^2)]≥1/2−τ²/6,
and continuity/nonnegativity for the L−D gap; sufficiency follows by direct equality. The uniform octahedron realizes these conditions throughout the low phase. Write h=1−2/τ²∈[−1,0]. For t∈[−1,1], the inequality D(t)≥0 is equivalent to t=−1 or t≥h, because D=(τ²/4)(1+t)(t−h). Thus the pair condition is exactly
  x·y ∈ {−1}∪[h,1] for all x,y∈S.
The source's 2013 Corollary5.1 already establishes the low-phase generically timelike property; our equality conditions are the direct polynomial moment proof. At τ_c=√2 the antipodal t=−1 zero is permitted.

### 2. Interval √(3/2)<τ≤√2: octahedron only

Here −1/3<h≤0. Fix x∈S. If −x∉S, then every actual support y has t=x·y∈[h,1], since t=−1 would imply y=−x on the unit sphere. On that interval, (t−h)(t−1)≤0, i.e.
  t²≤(1+h)t−h.
Integrate against μ. Balance gives ∫t dμ=0, isotropy gives ∫t² dμ=x^T(I/3)x=1/3. Thus 1/3≤−h<1/3, contradiction. Therefore −x∈S for every x∈S.

Choose one unit representative per antipodal support pair, i.e. per distinct unoriented support line. Any two representatives of distinct lines satisfy |x·y|<1/3: both x·y and (−x)·y must lie in [h,1], so |x·y|≤−h<1/3.

There can be at most three distinct lines. Indeed if four representatives existed, their 4×4 Gram matrix G is PSD of trace4 and rank≤3. Cauchy–Schwarz on its nonzero eigenvalues gives tr G²≥16/3; thus its 12 ordered off-diagonal squares sum to at least 16/3−4=4/3. But each is strictly less than 1/9, contradiction. Isotropy implies the support spans R³, so exactly three line pairs. The support is therefore six actual points, with positive atomic masses.

Let v_1,v_2,v_3 be the representatives, and let p_i be total mass of {v_i,−v_i}. The 3×3 matrix A with columns √(3p_i)v_i satisfies AA^T=I by isotropy. Hence A is orthogonal, so its column norms are one and columns orthogonal. Thus p_i=1/3 and the v_i form an orthonormal basis. Balance Σ_i(w_i^+−w_i^−)v_i=0 and linear independence give w_i^+=w_i^−=1/6. Conversely the uniform octahedron is a minimizer. This proves exact uniqueness up to rotation throughout the interval, including the endpoint √2.

### 3. Critical τ_0=√(3/2): all equality configurations

At τ_0, h=−1/3. First suppose some x∈S lacks its antipode in S. The scalar inequality of §2 becomes equality after integration, because now −h=1/3. Its continuous gap (t−h)(1−t) is nonnegative on the entire support angle range, so equality of its μ-integral forces gap zero on every support y. Therefore x·y∈{−1/3,1}; with y≠x the value is exactly −1/3.

This also means there is no antipodal pair anywhere in S. If y,−y∈S, neither equals x (because −x was excluded), and then x·y=−1/3 and x·(−y)=−1/3, impossible. Thus the preceding argument applies to every x∈S. Every two distinct support points have inner product −1/3. Any n such points have Gram matrix (4/3)I−(1/3)J, whose eigenvalue on the all-ones vector is (4−n)/3, so PSD requires n≤4. Thus S has at most four points. Isotropy forces at least three independent directions. If it had exactly three points, they would be linearly independent (rank3), contradicting positive weights summing to a zero mean. Hence exactly four points forming a regular tetrahedron. Its Gram kernel is the all-ones line, so the positive weights giving zero mean and sum1 must all be 1/4. This is the uniform tetrahedral law. It and its antipodal image satisfy the minimizer conditions.

In the other case every support point has its antipode in S. Representatives on distinct lines now have |dot|≤1/3. There are at most four lines: five would yield a PSD trace5 rank≤3 Gram matrix and ordered off-diagonal squared sum≥25/3−5=10/3, whereas 20 ordered off-diagonal entries each ≤1/9 give ≤20/9<10/3. Isotropy again forces at least three lines. If there are exactly three, the square covariance factor proof of §2 gives precisely the uniform octahedron.

If there are exactly four, the Welch calculation for four lines gives both lower and upper 4/3, so equality holds. Every off-diagonal |dot|=1/3, and trace/rank equality means the three nonzero Gram eigenvalues are all 4/3. Thus the Gram matrix is G=(4/3)(I−aa^T) for a real unit vector a spanning its one-dimensional kernel. Its diagonal entries one force a_i²=1/4 for all four indices. Flip representative signs so that a=(1,1,1,1)/2. Then G has every distinct inner product −1/3, so the oriented representatives v_i form one regular tetrahedron; the four antipodes form its opposite tetrahedron. (Their union is a cube's vertex set up to rotation.)

Let p_i be total mass of the antipodal pair on line i. Evaluate isotropy on unit v_i:
  1/3=v_i^T M v_i=p_i+Σ_{j≠i}p_j/9=p_i+(1−p_i)/9.
Thus p_i=1/4. Let c_i=w_i^+−w_i^− be the signed difference of its two atomic masses. Balance Σ_i c_i v_i=0 and the tetrahedron's one-dimensional Gram kernel imply all c_i equal to a common c. Hence w_i^+=1/8+c/2 and w_i^−=1/8−c/2. These equal θ/4 and (1−θ)/4, respectively, where θ=1/2+2c. With all eight support points actually present, θ∈(0,1); endpoints θ=0 or1 recover the preceding pure tetrahedral laws.

Conversely every such mixture has mean zero and covariance I/3 because each tetrahedron law does, and all actual pair inner products among the eight points are in {−1,−1/3,+1/3,1}, meeting the exact threshold condition. It is therefore a global minimizer. This completes exhaustive equality classification at τ_0 including zero endpoint weights. All support possibilities are finite.

### 4. Every smaller τ admits continuous full-support-dimension minimizers

Let 1≤τ<τ_0, so h<−1/3. Use the four regular tetrahedron vertices with sign patterns (+,+,+), (+,−,−), (−,+,−), (−,−,+), each divided by √3. Distinct pair inner products are −1/3. Choose δ>0 so 2δ<−1/3−h, and δ small enough that the four caps are disjoint. Around each vertex take the closed spherical chordal cap of radius δ, with its normalized Haar restriction, and average these four laws with weights 1/4. This is an absolutely continuous probability measure and its support contains genuine nonempty open caps.

Its mean is zero and covariance scalar I/3: the measure is invariant under every two-coordinate sign flip preserving the even sign-parity tetrahedron and under cyclic permutation of coordinates, since these are orthogonal maps permuting cap centers and preserving cap radius and Haar measure. Pair sign flips force each mean coordinate zero and every off-diagonal second moment zero (choose a flip changing exactly one of the pair's coordinates), and cyclic coordinate permutations force diagonal moments equal. Trace one then gives I/3.

For any support x,y in caps with centers v_i,v_j, the unit-vector inner-product estimate
  |x·y−v_i·v_j|≤||(x−v_i)||·||y||+||v_i||·||y−v_j||≤2δ
shows x·y≥−1/3−2δ>h (also for i=j since center dot1). Hence D≥0 and L=D on the whole support product. The exact moment criteria of §1 prove this continuous law minimizes globally. This works with arbitrarily small positive cap radius even when τ is extremely close to τ_0 from below, and for τ=1 as well.

Combining §§2–4 with the dual-audited τ>√2 theorem proves the sharp all-minimizers-discrete threshold τ_0=√(3/2). The original 2013 paper's Example5.2 gives one narrower continuous range τ<1.00157, and its numerical plot names tetrahedron and octahedron; the exact proof here extends continuous existence throughout the actual allowable interval and determines complete intervening equality classifications. Exact prior searches on this threshold and octahedron/tetrahedron uniqueness did not yield a prior full classification. Priority remains provisional. Do not claim novelty for the known timelike C2.2 low phase or existence of the named finite configurations. No machine verification or publication by this agent.
