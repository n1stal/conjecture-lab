# Counterexamples with arbitrarily long internal edges to the Frigerio–Moraschini hyperideal tetrahedron volume conjecture
**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending. An explicit counterexample for every sufficiently large lower length bound, and one concrete finite witness; no numerical volume integration.

## 1. Precise original scope, primary facts, and prior
Roberto Frigerio and Marco Moraschini, “On volumes of truncated tetrahedra with constrained edge lengths,” arXiv:1801.05326v3 (2018, v3 April 2019), https://arxiv.org/pdf/1801.05326; Periodica Mathematica Hungarica 79 (2019), 32–49, DOI 10.1007/s10998-018-00277-8, https://link.springer.com/article/10.1007/s10998-018-00277-8 (published online December 17, 2018). arXiv metadata also calls these hyperideal tetrahedra. Their literal Conjecture 3 (arXiv p.4 lines143–148) asserts that for every positive ℓ, the unique regular compact truncated tetrahedron Δ_ℓ whose six internal edge lengths are all ℓ maximizes volume among all compact truncated tetrahedra with six internal lengths ≥ℓ. Their Theorem1 proves this under ℓ≤ℓ0=arcosh((3+√3)/4), an important result applied to ideal simplicial volume of hyperbolic 3-manifolds with boundary. We do not contradict or change that known small-length theorem or its applications.

The geometric objects are exactly §1: compact hyperbolic truncated tetrahedra with four geodesic triangular truncation faces and four lateral hexagons, truncation planes perpendicular to adjacent lateral faces. Internal edges join truncation triangles and are labeled e_ij by their endpoints, θ_ij are interior dihedral angles along these internal edges, and ℓ_ij are their finite nonnegative hyperbolic lengths. All our witnesses have STRICTLY positive finite internal lengths and all four vertices fully truncated; partially ideal tetrahedra occur only as heuristic limiting language, not as witnesses or assumptions.

We use only primary established results explicitly recalled in their paper:
- §1.1, arXiv p.6, angle chart Θ maps marked tetrahedron isometry classes bijectively/diffeomorphically to the six positive interior angles satisfying that the sum of the three incident angles at each vertex is strictly less than π (cites Frigerio–Petronio 2004, Prop2.6).
- §1.1 equations (1),(3),(4), exact cosh internal length as angle formula, restated below.
- §2 equation (6), arXiv p.8, Lobachevsky–Schläfli d vol=−½ Σ_{i<j} ℓ_ij dθ_ij; smoothness on angle chart. Lemma2.2 also proves regular volume decreases with internal length. These are classical/credited, not our innovations.
- The paper's separate Conjecture4.1 p.18 predicts that replacing all angles by their mean preserves the lower internal length constraint; their proof shows it would imply Conjecture3. Our same family refutes 4.1 directly, as well as 3. We make no claim on Conjecture4.2 (orbit hull intersection).

Targeted searches by exact authors/title/identifier, both conjecture numbers, "regular hyperideal tetrahedra" volume constrained long edges, partially ideal limiting variants, post-2019 citations and 2026 registries (Conjectures.io/Palomar/Delphi/Hexagon/Trureturing/aiXiv/LTS/MathDB) did not identify a prior disproof of this exact assertion. MathDB p338220 still lists the Conjecture open: https://mathdb.com/p/338220/maximal-volume-conjecture-for-truncated-tetrahedra-with-equa . Related recent arXiv:2610.25217 concerns the distinct Costantino–Frigerio–Martelli–Petronio geometric triangulation conjecture, not this volume problem. General hyperideal/partially ideal volume formulas and angle concavity are known; no novelty claimed for those. Priority provisional, registry search not exhaustive. The new mechanism exploits three almost-ideal vertices and one genuinely hyperideal vertex to increase volume while all six internal lengths diverge.

## 2. Full exact result
For every ℓ≥arcosh(100000), there exists a compact truncated hyperbolic tetrahedron Δ in the source's actual T_ℓ for which

vol(Δ)−vol(Δ_ℓ)>9/10240−57/100000>0.   (A)

The same Δ has mean dihedral angle whose regular tetrahedron internal length is <ℓ, refuting Conjecture4.1. A concrete finite witness is below with explicit angles involving only π and 10^(−12), and threshold ℓ=arcosh(100000). No approximation is needed. This proves a full disproof of the original all-ℓ maximal-volume conjecture, in fact for an entire unbounded range.

## 3. A symmetric two-parameter family of compact fully truncated tetrahedra
Put t0=π/24. For 0<ε≤π/24 and 0≤t≤t0, define two angles
a=π/3+t/2−ε,
b=π/3−t−ε.
Assign θ12=θ13=θ23=a to the triangle of vertices {1,2,3}, and θ14=θ24=θ34=b to the three edges incident to vertex4. At each vertex among 1,2,3 the incident angle sum is 2a+b=π−3ε<π; vertex4 sum is 3b=π−3t−3ε<π. All angles are positive: a≥7π/24>0, b≥π/4>0. Hence by the exact primary angle chart these data realize unique compact fully truncated tetrahedra Δ_ε(t) for every parameter in the interval. The path t↦Δ_ε(t) is smooth. At t=0 it is the regular fully truncated tetrahedron with angle π/3−ε.

Write A=cos a, B=cos b, q=2A²+B−1. Since b<π/3, B>1/2. Since 2a+b<π and angles acute, A>cos((π−b)/2)=sin(b/2), so 2A²>1−B and q>0. Symmetry gives two internal lengths L_a (three triangle edges) and L_b (three edges to vertex4), both positive and finite.

In source eq(1), for each vertex i, d_i=2 cosθ_ij cosθ_ik cosθ_il+cos²θ_ij+cos²θ_ik+cos²θ_il−1 over its incident edges. For 1,2,3 this becomes
d=(1+B)q,
and for vertex4 it becomes
d_4=(1+B)²(2B−1).
In source eq(3),(4), for distinct i,j and the other labels k,l,
cosh ℓ_ij = c_ij/√(d_i d_j),
c_ij=cosθ_ij(cosθ_il cosθ_jk+cosθ_ik cosθ_jl)
       +cosθ_il cosθ_jl+cosθ_ik cosθ_jk+cosθ_kl sin²θ_ij.
For an edge of type a (both endpoints in first triple), substitute
c_a=2A²B+B²+A²+B(1−A²)=(1+B)(A²+B).
For an edge of type b (one endpoint vertex4), substitute
c_b=2AB²+2AB+A(1−B²)=A(1+B)².
Therefore the exact length formulas are
cosh L_a=(A²+B)/q,
cosh L_b=A√(1+B)/√[q(2B−1)].   (1)
At t=0 these agree with the regular formula below.

## 4. Uniform strict volume increase along the path
The primary Schläfli differential gives exactly
d/dt vol(Δ_ε(t))
=−½(3 L_a·(1/2)+3 L_b·(−1))
=(3/2)(L_b−L_a/2).   (2)
We show the bracket is bounded positively away from zero throughout the entire parameter rectangle.

By cosh²(x/2)=(1+cosh x)/2 and (1),
cosh² L_b / cosh²(L_a/2)
= 2 A²(1+B)/[(2B−1)(3A²+2B−1)]
=1+[A²(5−4B)−(2B−1)²]/[(2B−1)(3A²+2B−1)].   (3)
All denominators positive since B>1/2 and A>0.

Our angle bounds give a≤π/3+π/48=17π/48<3π/8 and b≥π/4, so
A²≥cos²(3π/8)=(2−√2)/4>1/8
(using √2<3/2), and .5<B≤√2/2<1.
Thus the numerator of the added fraction in (3) is at least
(5−2√2)/8−(√2−1)²=(14√2−19)/8=δ>0.
Indeed 14√2>19 follows by squaring 392>361. Its denominator is ≤1·4=4 because 2B−1≤1 and A²≤1. Consequently
cosh L_b / cosh(L_a/2) ≥ sqrt(1+δ/4)=e^κ,
where κ=(1/2) log(1+δ/4)>0.

For any x≥0 and κ≥0, cosh(x+κ)=cosh x coshκ+sinh x sinhκ ≤cosh x (coshκ+sinhκ)=e^κ cosh x. Since cosh strictly increasing on [0,∞), the preceding ratio implies L_b≥L_a/2+κ. In particular this bound is valid all the way from t=0 to t=t0, uniformly in ε, with no limit exchange.

By (2) and integration,
vol(Δ_ε(t0))−vol(Δ_ε(0)) ≥(3/2) κ t0 >9/10240.   (4)
For the final exact rational estimate, √2>7/5 gives δ>(14·7/5−19)/8=3/40. Thus κ>(1/2) log(1+3/160)≥3/640, since log(1+x)=∫_0^x 1/(1+s) ds≥x/2 for 0≤x≤1. Also t0=π/24>1/8 as π>3. Hence (3/2)κ t0>(3/2)(3/640)(1/8)=9/10240. This proves a fixed positive volume gain over the starting regular tetrahedron, independent of how small ε is.

## 5. The regular large-length limit and its explicit error
Write V_r(θ) for the volume of the regular truncated tetrahedron with all six angles θ∈(0,π/3). Setting A=B=c=cosθ in the primary length formula (or substituting into eq(1),(3),(4)) gives
cosh ℓ_r(θ)=c/(2c−1).   (5)
For example d=(1+c)²(2c−1), c_edge=c(1+c)², as required. The map θ↦ℓ_r is strictly increasing from 0 to∞: c decreases from1 to1/2 and c/(2c−1) is strictly decreasing as a function of c on c>1/2. Thus every finite positive regular length ℓ corresponds to exactly one θ∈(0,π/3).

Schläfli along the all-six-angle diagonal gives V_r'(θ)=−3 ℓ_r(θ). For θ≥π/6, write η=π/3−θ>0. Since
2cosθ−1=2∫_θ^{π/3} sin s ds ≥η,
one has coshℓ_r≤1/η and ℓ_r≤log(2/η), using arcosh x=log(x+√(x²−1))≤log(2x) for x≥1. This bound is integrable at η=0, so the decreasing function V_r has a finite limit
V_* = lim_{θ↑π/3} V_r(θ).
This is the usual regular ideal tetrahedron volume, but its numerical value or even that identification is not needed. In particular the initial regular tetrahedron at t=0 has vol(Δ_ε(0))≥V_* for every ε. The fundamental theorem of calculus, first on compact subintervals and then via this integrable bound, yields
0≤V_r(θ)−V_* ≤3η[1+log(2/η)] whenever θ≥π/6.   (6)

Now suppose ℓ≥arcosh(100000) and let L=coshℓ≥100000. The regular angle θ_ℓ satisfying (5) has cosθ_ℓ=L/(2L−1)≤2/3<√3/2 because L≥2, hence θ_ℓ≥π/6. Also
η_ℓ=π/3−θ_ℓ≤2 cosθ_ℓ−1=1/(2L−1)≤1/L≤1/100000.
The function η↦η(1+log(2/η)) is increasing for 0<η<2 (derivative log(2/η)>0), so (6) gives
vol(Δ_ℓ)−V_* ≤(3/100000)(1+log 200000) <57/100000.   (7)
Indeed e>2 implies e^18>2^18=262144>200000, so log200000<18. Every bound is exact.

## 6. All six internal lengths of the endpoint can be made arbitrarily large, quantitatively
Fix t=t0 and set a0=π/3+t0/2=17π/48, b0=π/3−t0=7π/24. Then a=a0−ε, b=b0−ε. At ε=0, 2a0+b0=π, hence
2cos²a0+cos b0−1=0.
The function q(ε)=2cos²(a0−ε)+cos(b0−ε)−1 has derivative
q'(ε)=4 cos(a0−ε) sin(a0−ε)+sin(b0−ε)≤2+1=3
throughout 0≤ε≤π/24, using 2sin x cos x≤1. Since q(0)=0 and q(ε)>0 for ε>0, integration gives 0<q(ε)≤3ε.
At the endpoint, the first length in (1) satisfies
cosh L_a=(A²+B)/q ≥1/(6ε),
because B>1/2. The second satisfies
cosh L_b=A√(1+B)/√[q(2B−1)] ≥1/(6√ε),
because A≥1/√8>1/3, √(1+B)>1, 2B−1≤1, q≤3ε and √3<2. Since ε≤π/24<1, both lengths obey
min{cosh L_a,cosh L_b} ≥1/(6√ε).   (8)
In particular both internal length types diverge as ε→0, notwithstanding the fourth vertex's angle sum bounded below π. This explains why the volume obstruction survives arbitrarily large lower bounds: all six edges meet at least one almost-ideal vertex.

For any ℓ≥arcosh(100000) take ε=1/[36(coshℓ)²]>0, automatically ≤π/24 and <1. Then (8) gives all six internal lengths ≥ℓ by monotonicity of cosh on nonnegative lengths, so Δ=Δ_ε(t0) is literally a member of T_ℓ. Thus no limiting partially ideal tetrahedron is used as the counterexample.

## 7. Strict counterexamples to Conjecture3 and 4.1
The volume estimates (4) and (7), together with the starting regular volume ≥V_*, yield for this explicit compact tetrahedron
vol(Δ)−vol(Δ_ℓ)>9/10240−57/100000>0.
The strict positive comparison is exact: 9·100000=900000>57·10240=583680. This proves (A) for every ℓ≥arcosh(100000), contradicting the actual global volume inequality of Conjecture3, not just its uniqueness.

If a single concrete finite witness is preferred, use lower threshold ℓ=arcosh(100000) and ε=10^(−12) at endpoint t0=π/24:
θ12=θ13=θ23=17π/48−10^(−12),
θ14=θ24=θ34=7π/24−10^(−12).
The angle sums are strictly <π and positive; (8) gives min cosh internal length ≥1/(6·10^(−6))>100000, so admissibility is exact. The uniform gain and explicit regular tail comparison already prove its volume exceeds regular. No length or volume decimals are involved.

This family also directly refutes Conjecture4.1 in the source's conclusion. Its mean angle is
θ_mean=(a+b)/2=π/3−t0/4−ε.
It is ≥π/6 since ε≤π/24, and its deficiency η_mean=t0/4+ε≥π/96>1/32. Formula (5) and the bound used in (6) give cosh ℓ_r(θ_mean)≤1/η_mean<32. But all our endpoint internal lengths have cosh≥100000. Thus the regularized mean-angle tetrahedron is not in T_ℓ, precisely contrary to 4.1. The main volume disproof did not require assuming or disproving a stronger claim; it is direct.

The authors' proved small-ℓ theorem remains untouched, and the exact minimal threshold at which the volume-maximizer ceases to be regular is not determined here. Conjecture 4.2 is directly refuted in the companion argument below. Full original all-positive-ℓ conjecture is nevertheless refuted by actual admissible tetrahedra, with a uniform positive quantitative volume gap for all sufficiently large ℓ.


## Supplement: disproof of Frigerio–Moraschini Conjecture 4.2 (orbit hull)
Released December 9, 2026 after two independent audits. Companion to the proof of Conjectures 3 and 4.1. This settles the remaining explicit conjecture in the source, by the very same geometric family. No numerical computations.

## Exact statement
Frigerio–Moraschini arXiv:1801.05326v3, https://arxiv.org/pdf/1801.05326, p.18 Conjecture4.2 (lines942–949) states: for ℓ and a nonregular marked compact truncated tetrahedron Δ∈T_ℓ, let O_Δ be the convex hull in the angle chart O of its finite S4 orbit {Θ(σ·Δ)}. It predicts that O_Δ intersects Θ(T_ℓ) at a non-orbit point. We prove the opposite equality of sets for a family of nonregular compact tetrahedra with all internal lengths arbitrarily large:
O_Δ ∩ Θ(T_ℓ) = {Θ(σ·Δ):σ∈S4}.   (1)
Here ℓ is chosen to be the minimum actual internal length of Δ, exactly as allowed by the original. A previous full volume disproof alone would not automatically disprove 4.2 (their implication needs existence of a maximum on noncompact T_ℓ); the following is a direct proof. Targeted searches of exact Conj4.2 title/number and source citation found no prior disproof; priority provisional. The known small-ℓ theorem remains unaffected.

## 1. Orbit angle parametrization and admissibility
Use t0=π/24 and 0<ε≤π/24 as in the main proof. The original angle assignment has
a=17π/48−ε, b=7π/24−ε, D=a−b=π/16>0,
three edges of angle a within vertices {1,2,3} and three edges of angle b incident to exceptional vertex4. It is nonregular and actual compact truncated by the primary angle-chart criterion, as before.

There are exactly four distinct points in its S4 angle orbit, one for each choice of exceptional vertex. Their convex hull has a parametrization by probability weights p=(p_1,p_2,p_3,p_4) with p_i≥0 and Σp_i=1:
θ_ij(ε,p)=a−D(p_i+p_j).   (2)
Indeed the coefficient of b in the average of a/b angles is the total weight of the two endpoint vertices being exceptional. At a pure weight p=e_k, (2) gives the corresponding original orbit point. This affine map from the weight simplex is injective: if (p_i−q_i)+(p_j−q_j)=0 for all distinct i,j, choosing three distinct indices forces all differences zero. Thus p is nonvertex exactly when the angle tuple is non-orbit.

Every angle tuple (2) is in O, the open admissible chart, for ε>0: since 0≤p_i+p_j≤1, all angles lie in [b,a]⊂[π/4,17π/48]⊂(0,π/2). At vertex i,
Σ_{j≠i} θ_ij = 3a−D(1+2p_i)=2a+b−2Dp_i=π−3ε−2Dp_i<π.
So no singular or nongeometric point is being tested.

## 2. Isolate the only small factors in the cosh length denominator
For three incident angles X,Y,Z at a vertex, put s=(X+Y+Z)/2. The primary denominator d_i from eq(1) factors as
2 cos X cos Y cos Z+cos²X+cos²Y+cos²Z−1
=4 cos s cos(s−X) cos(s−Y) cos(s−Z).
To verify exactly, use
2 cos s cos(s−X)=cos X+cos(Y+Z),
2 cos(s−Y) cos(s−Z)=cos X+cos(Y−Z).
Their product expands to cos²X+2cos X cos Y cos Z +cos(Y+Z)cos(Y−Z), with last product cos²Y+cos²Z−1.

For our orbit chart put x=3ε/2. Then s_i=π/2−x−Dp_i, so
d_i=sin(x+Dp_i) F_i(ε,p),  F_i=4∏_{j≠i} cos(s_i−θ_ij).
On the closed compact rectangle 0≤ε≤π/24, p in the weight simplex, F_i extends as a strictly positive smooth function. Indeed θ_ij∈[π/4,17π/48] and s_i lies between 3π/8 and π/2, so s_i−θ_ij lies between π/48 and π/4, hence every cos factor is positive bounded away from zero. These bounds remain valid at ε=0 even when a vertex becomes ideal (only the explicit sine factor vanishes).

The primary cosh length numerator c_ij(ε,p) from eq(4) is a smooth strictly positive function on the same compact set: all cosines of edge angles are positive, its two positive-product addends and the first positive-product term suffice, and the sin² term is nonnegative. Thus
H_ij(ε,p)=c_ij(ε,p)/sqrt(F_i(ε,p)F_j(ε,p))
is smooth and strictly positive on a neighborhood of this compact set (everything in denominator remains positive by continuity). In particular all H_ij have a common finite upper bound M and all partial derivatives ∂_{p_k}log H_ij have a common finite absolute upper bound B there.

For every ε>0 and p, the exact length formula is therefore
cosh ℓ_ij(ε,p)=H_ij(ε,p)/sqrt[sin(x+Dp_i) sin(x+Dp_j)].   (3)
Note 0<x≤π/16 and x+Dp_i≤π/8, so the sines are positive and increasing and derivatives cos bounded below by 1/2 in this range.

At an orbit vertex, the length types L_a(ε),L_b(ε) are those in the main proof eq(1) specialized t0. Both tend to∞ as ε→0, and
cosh L_a/cosh L_b =[(A²+B) sqrt(2B−1)]/[A sqrt(1+B) sqrt(q)]→∞,
where A=cos a, B=cos b, q=2A²+B−1→0. The numerator and the other denominator factors have finite strictly positive limits because b0<π/3 and a0,b0 acute. Hence for sufficiently small ε the actual minimum of all six edges at every orbit vertex is L_b(ε), and L_b(ε)→∞. Choose the threshold ℓ=L_b(ε), an admissible positive real with no approximation. Every orbit vertex belongs to T_ℓ.

## 3. Every nonvertex convex combination has a shorter edge
We prove uniform exclusion over all nonvertex weights p for all sufficiently small ε.

### Near an orbit vertex (uniform all arbitrarily small perturbations)
Let p_k=max_i p_i, and write r=1−p_k. For nonvertex p, r>0. Choose j≠k with p_j≥r/3 (largest other weight). Suppose first r≤1/2. Compare the cosh length of edge kj at p to its value L_b at the pure weight e_k. From (3),
log[cosh ℓ_kj(ε,p)/cosh L_b(ε)]
= log[H_kj(ε,p)/H_kj(ε,e_k)]
  −(1/2)log[sin(x+D(1−r))/sin(x+D)]
  −(1/2)log[sin(x+Dp_j)/sin x].   (4)

The first term is at most 2 B r, since along the segment from e_k to p the coordinate derivative of log H is bounded by B, and the L1 distance ||p−e_k||_1=2r. This is a uniform Lipschitz estimate valid on the compact set including ε=0, since the small sine factors have already been separated. The second term is nonnegative but at most (D r/2) cot(D/2): use the integral of cot s (derivative of log sin s) from x+D(1−r) to x+D, whose length is Dr and whose lower endpoint ≥D/2. The cotangent is decreasing on this positive interval. This bound is uniform as ε→0.

For the last term, use cos s≥1/2 on [0,π/8] to obtain
sin(x+Dp_j)−sin x ≥ Dp_j/2.
Since sin x≤x=3ε/2, this yields
sin(x+Dp_j)/sin x ≥ 1+Dp_j/(3ε) ≥ 1+Dr/(9ε).
Set c=D/9>0 and C=2B+(D/2)cot(D/2)>0. Then (4) implies
log[cosh ℓ_kj/cosh L_b] ≤ C r−(1/2)log(1+c r/ε).   (5)

To make this rigorously negative uniformly for all small nonzero r, apply log(1+y)≥y/(1+y) for y≥0 (integrating 1/(1+s) on [0,y]). Thus the right-hand side of (5) is at most
r [ C−c/(2(ε+c r)) ].
Choose fixed r0=min(1/2,1/[8(C+1)])>0 and restrict ε≤c/[8(C+1)]. For 0<r≤r0 one has ε+c r≤c/[4(C+1)], so c/[2(ε+c r)]≥2(C+1)>C, making (5) strictly negative. Therefore ℓ_kj(ε,p)<L_b(ε)=ℓ. This argument handles every arbitrarily tiny nonzero perturbation from the orbit points with the same ε bound; no pointwise limit gap.

### Away from orbit vertices
For r≥r0, take the same largest weight p_k≥1/4 and second-largest p_j≥r0/3. By (3), the common upper bound M for H gives
cosh ℓ_kj(ε,p) ≤ M / sqrt[sin(D/4) sin(D r0/3)],
a finite constant independent of ε, as the sine is increasing on this parameter range. But cosh L_b(ε)→∞, so for all sufficiently small ε (uniform in p) this edge has cosh <cosh L_b(ε), hence length<ℓ.

Combine the two regions: there exists ε_*>0 small enough for the minimum-type observation in section2, the near-vertex inequality, and the away bound simultaneously, such that for every 0<ε≤ε_* and every nonvertex weight p, some actual internal length satisfies ℓ_ij(ε,p)<ℓ=L_b(ε). Thus no nonvertex angle tuple belongs to Θ(T_ℓ). All pure weights do belong, proving equality (1).

Because L_b(ε)→∞, we may additionally ensure ℓ≥arcosh(100000), and then the same tetrahedron already refutes main Conjecture3 and mean-angle Conjecture4.1 by the companion proof. This directly disproves all three exact conjectures of the source, without relying on existence/nonexistence of a volume maximizer on T_ℓ or on incomplete limits. The fully rigorous compact geometry and all-angle constraints use their own primary chart.

End of supplement.


## 4. Optional completely explicit simultaneous witness
An alternate uniform argument gives the same orbit exclusion for the fixed ε=10^−12 already used in the main theorem, avoiding an unspecified ε_*. Write D=π/16, x=3ε/2. Let i maximize p_i=1−r, j maximize the other weights, so 0<r≤3/4 and p_j≥r/3. Since every sum of two coordinates p_k+p_l differs from its value at e_i by at most r, each angle varies from that orbit vertex by at most Dr<r/4.

First, in the factorization of d_i and d_j the six cosine arguments s_v−θ_vw have absolute value at most π/3 throughout the segment, and each varies by at most 3Dr/2<3r/8 (each is a signed half-sum of the three incident angles). On this interval the absolute derivative of log cos is |tan|≤√3<2. The ratio of the combined six-factor product at p to its value at e_i is therefore at least exp(−9r/2).

Next, concavity of sin on [0,π/2] gives sin(x+D(1−r))/sin(x+D)≥1−r. For the other vertex, x+D<1/3 implies
sin(x+Dp_j)/sin x ≥ 1+ Dp_j/(2 sin x) ≥ 1+r/(48ε),
using cos≥1/2, D>3/16, p_j≥r/3 and sin x≤3ε/2. Thus the product of the two sine ratios is at least
(1−r)(1+r/(48ε)) ≥ 1+[(192ε)^−1−1]r.
With ε=10^−12 this is strictly greater than exp(9r), because exp(9r)≤1+(exp(9)−1)r by convexity for 0≤r≤1, exp(9)<3^9, and (192ε)^−1>3^9. Combining the sine and cosine factors, we obtain
[d_i(p)d_j(p)]/[d_i(e_i)d_j(e_i)] > exp(9r/2).

For the numerator, the five positive monomials in primary formula (4) are products of two or three cosines or one cosine times two sine factors. Every angle lies in [π/4,3π/8], where the absolute logarithmic derivatives of cos and sin are respectively tan θ≤1+√2<3 and cot θ≤1. The variation in log of each monomial is at most 9Dr<9r/4. Positivity and summation therefore give c_ij(p)/c_ij(e_i)≤exp(9r/4). Its squared ratio is ≤exp(9r/2). The exact length formula now implies cosh ℓ_ij(p)<cosh L_b(ε).

Finally, L_b is indeed the smaller type at this explicit ε: from b≤π/3−π/24 and integration of sin≥1/2 from b to π/3 one has 2B−1≥π/24>1/8, while A²+B≥1/2, A sqrt(1+B)<2 and 0<q≤3ε. The ratio formula in section 2 yields cosh L_a/cosh L_b ≥1/(16 sqrt(3ε))>1. Hence taking ℓ=L_b(10^−12) gives the exact orbit exclusion for this particular compact geometry. The main theorem's lower bound cosh L_b≥1/(6 sqrt ε)>100000 and volume comparison show that this very same ε and threshold ℓ also refute Conjectures 3 and 4.1. This is a uniform exact finite witness, not a numerical test.

**Stronger positive characterization.** The independently reviewed [sharp asymptotic and exact eventual global maximizer theorem](ASYMPTOTIC-AND-MAXIMIZER.md) goes beyond the counterexample: for all sufficiently large lower edge bounds, the unrestricted optimum exists and is a unique asymmetric isometry class with exactly three active length constraints, and an explicit first-order volume asymptotic.
