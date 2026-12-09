# Mouchet 2005 C6: exact six-point angular-energy maximum, unique regular octahedron

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.


## Primary original and exact endpoint

Amaury Mouchet, "Upper and lower bounds for an eigenvalue associated with a positive eigenvector", arXiv:math/0505541v1 (2005), J. Math. Phys. 47 (2006), 022109, DOI 10.1063/1.2168124, https://arxiv.org/pdf/math/0505541 p.11 §4, Conjecture 2 (C6): in d=3 the global supremum F_6 is 12(1+√2), obtained by the six vertices of a regular octahedron. The objective F_N sums all three cosines in each unordered triangle of distinct points, with no assumed convexity, equal radius, centering, or symmetry. Equivalent question repeated in J.-B. Hiriart–Urruty, "A new series of conjectures and open questions in optimization and matrix analysis", ESAIM COCV 15 (2009), 454–470, pp.458–459 Problem4, https://www.numdam.org/item/COCV_2009__15_2_454_0.pdf. Same angular-energy problem in Mouchet arXiv:nucl-th/0506069v2 (2005), Nuclear Physics A 765 (2006), 319–341; earlier numerical Rebane work concerned candidate configurations. C6 is an explicitly distinct named original conjecture, not a new finite restriction of another conjecture. We prove global exact value and uniqueness up to translation, positive scale, orthogonal transformation and relabeling. Separate C5 remains; C8 was disproved by Zhao arXiv:2610.03207 (Oct2 2026), and C∞ is separate Spin's recent candidate.

Prior screen Dec9: targeted searches "Mouchet"+"C6"+"angular energy"+"octahedron"+"proof", exact radical and title, equivalent maximum sum Euclidean distances under prescribed total squared radius or moment of inertia, and named registries Conjectures.io, Palomar, Hexagon, LTS, ProofXiv, GitHub. No C6 unrestricted proof located. Fejes Tóth and Cohn–Kumar spherical energy optimization already show octahedron optimal on a prescribed sphere, but do not assume arbitrary independent radii; the proof below explicitly treats those. Prior-art coverage incomplete; not a conclusive novelty assertion.

## Theorem

Let x_1,...,x_6 be any six distinct points of R³. Define U(z)=z/|z| for z≠0 and U(0)=0. Define F_6 as Σ_{i<j<k}[U(x_j−x_i)·U(x_k−x_i)+U(x_i−x_j)·U(x_k−x_j)+U(x_i−x_k)·U(x_j−x_k)]. This is literally the original cosine objective even for collinear triples. Then
  F_6 ≤ 12(1+√2),
with equality precisely for regular octahedron vertex sets.

We first prove the following stronger auxiliary inequality for arbitrary vectors y_1,...,y_6∈R³ (coincident vectors allowed):
  S(y)=Σ_{i<j}|y_i−y_j| ≤ (6+12√2) sqrt((Σ_i|y_i|²)/6).       (1)
If the right side is not zero, equality holds iff y_i are a centered regular octahedron (one orthogonal axis pair on each of three axes, all same radius).

## 1. A radial deficit inequality

Let a_1,...,a_6≥0, Σ a_i=6, and q_ij=(a_i+a_j)/2. Define radial deficits
  A=6−Σ_i√a_i ≥0,
  B=15−Σ_{i<j}√q_ij ≥0.
The inequalities follow Cauchy or Jensen since the means of a_i and q_ij are both 1.

**Lemma:** B≥A/4.

Proof. Maximize the continuous function H(a)=Σ_{i<j}√q_ij−(1/4)Σ√a_i over the compact nonnegative simplex Σ a=6. At a maximum all positive entries are equal. To prove this, take any two positive entries t and M−t with 0<t<M/2, unequal; fix their sum M and the other four entries b_j≥0. The varying part of H is
 h(t)=(1/√2)Σ_{j=1}^4 [√(t+b_j)+√(M−t+b_j)]−(√t+√(M−t))/4.
The pair between the two entries is constant. Set Δ_b(t)=(t+b)^(−1/2)−(M−t+b)^(−1/2)>0 on (0,M/2), and R_b(t)=Δ_b(t)/Δ_0(t). Then
  2 h'(t)/Δ_0(t) = (1/√2)Σ_j R_{b_j}(t)−1/4.               (2)
For b=0, R_0=1. For b>0, R_b is strictly increasing in t on this interval. Explicitly, set p=t(M−t), c=bM+b²>0. Rationalizing the differences gives
 R_b(t)=sqrt(p/(p+c)) sqrt((M+2√p)/(M+2b+2√(p+c))).
Both factors strictly increase as p increases, and p strictly increases on (0,M/2). The first is immediate; for the ratio inside the second square root the derivative of its log with respect to p is
  1/[√p (M+2√p)] − 1/[√(p+c)(M+2b+2√(p+c))] >0.
If some b_j>0, (2) is strictly increasing in t. Thus any stationary point in (0,M/2) has h' negative strictly before and positive strictly after; it is a strict minimum, never a local maximum. If all b_j=0, (2)=4/√2−1/4>0, so h has no interior stationary point. Since the original selected t is positive and unequal and the variations in this open interval are feasible, a maximum cannot have two unequal positive entries. (Support size1 is already equal.)

It remains six explicit possibilities: k positive entries all 6/k, others 0, k=1,...,6. Then
 H_k=√(6k)[(2k−3)/4+(6−k)/√2]≤13.5=H_6.
The bracket is positive. Multiplying by 4 and squaring reduces this to
 k[(2k−3)²+8(6−k)²+4√2(2k−3)(6−k)] ≤486.
For exact verification use 7/5<√2<99/70 (both squared inequalities), lower bound only for k=1 where the radical coefficient is negative. Upper numerators after multiplying by 70 are, respectively,
  12110, 21228, 27702, 31800, 33810, 34020,
all ≤486·70=34020, strict for k<6. Therefore H≤13.5, equivalently B≥A/4. No numerical optimization or approximation is used.

## 2. Weighted quadratic bound for distances

It suffices to prove (1) when Σ|y_i|²=6, since the case all zero is trivial and positive scaling gives all others. Put a_i=|y_i|², q_ij=(a_i+a_j)/2, g_ij=y_i·y_j. For q>0, |g|≤√(a_i a_j)≤q, so z=|y_i−y_j|²/q=2−2g/q∈[0,4].

The quadratic
  p(z)=√2+(z−2)/(2√2)+c(z−2)²,  c=(2−3/√2)/4<0
majorizes √z on [0,4]. Indeed, writing w=√z∈[0,2], the exact factorization is
  p(w²)−w = c(w−√2)²(w−2)(w+2+2√2) ≥0,
where equality occurs exactly at w=√2 or w=2. Put k=−4c=3/√2−2>0. For every pair q>0 this gives
  |y_i−y_j| ≤ √(2q_ij)−g_ij/(√2 √q_ij)−k g_ij²/q_ij^(3/2).     (3)
If q=0, both vectors vanish and all terms are set to zero, so (3) remains valid.

## 3. Dimension-three weighted frame inequalities, including zero radii

We claim
  −Σ_{i<j} g_ij/√q_ij ≤ (1/2)Σ_i√a_i,                            (4)
  Σ_{i<j} g_ij²/q_ij^(3/2) ≥ (1/3)Σ_{i<j} a_i a_j/q_ij^(3/2)−(1/3)Σ_i√a_i.   (5)
The convention at q=0 is zero throughout (valid as continuous limit for the weighted expressions in question, though not q^{-p} alone).

For (4), let c_p=1/∫_0^∞ t^(p−1)e^(−t)dt>0 for p>0. Then q^(−p)=c_p∫_0^∞ t^(p−1)e^(−qt)dt for q>0 by substitution. For any t≥0,
 Σ_{i,j} e^(−q_ij t) g_ij = |Σ_i e^(−a_i t/2)y_i|²≥0.
Integrate with positive weight c_(1/2)t^(−1/2). Terms with q=0 have g=0 identically; each other term is absolutely integrable because q>0. Thus full weighted sum ≥0. Each diagonal weighted summand g_ii/√q_ii=√a_i when a_i>0 (zero otherwise), giving (4).

For (5), put M(t)=Σ_i e^(−a_i t/2) y_i y_i^T. It is a real symmetric positive semidefinite 3×3 matrix. Thus trace M²≥(trace M)²/3, by eigenvalue Cauchy or Hilbert–Schmidt Cauchy with identity. Expanding both sides gives
 Σ_{i,j} e^(−q_ij t) g_ij² ≥ (1/3) Σ_{i,j} e^(−q_ij t) a_i a_j.
Integrate with c_(3/2)t^(1/2), legitimately as above including zero q terms (their numerators vanish identically). Diagonal terms on each side equal √a_i. Subtract diagonals and divide by2 to obtain (5). No assumptions of centered vectors, equal radii, positivity of individual a_i, or full rank are required.

## 4. Finish exact distance maximum and equality

Sum (3), bound linear term by (4) and negative quadratic term by (5) (k>0). Since a_i a_j=q_ij²−(a_i−a_j)²/4, this yields
 S ≤ (√2−k/3)Σ_{i<j}√q_ij + (1/(2√2)+k/3)Σ_i√a_i 
     + (k/12) Σ_{i<j} (a_i−a_j)²/q_ij^(3/2).                 (6)
For a,b≥0 and q=(a+b)/2>0,
  (a−b)²/q^(3/2)
   = (√a−√b)²(√a+√b)²/q^(3/2)
   ≤ 4(√a−√b)²/√q
   ≤ 32 [√q−(√a+√b)/2].                                   (7)
The first inequality uses (√a+√b)²≤4q; the second uses the identity
 √q−(√a+√b)/2 = (√a−√b)²/[4(√q+(√a+√b)/2)]
and √q+(√a+√b)/2≤2√q. For q=0 both sides of (7) are zero by convention.

Summing (7) in (6), with each radius √a_i counted in five pairs, gives
 S ≤ C Σ√q_ij + D Σ√a_i,
where C=√2+7k/3>0, D=1/(2√2)−19k/3. Using the deficits A,B,
 S ≤ 15C+6D−CB−DA ≤ 15C+6D−(C/4+D)A,
because B≥A/4. The coefficient
  C/4+D = 1/√2−(23/4)k = 23/2−65/(4√2) >0
since 46√2>65, as follows by squaring 4232>4225. Also
  15C+6D = 12√2+6.
Thus S≤12√2+6, proving (1) with normalization. Note that the proof keeps exact constants through the narrow positive radial margin.

Equality forces A=0, hence all a_i=1 by strict concavity or the Cauchy equality case. It also forces equality in every (3): all subsequent inequalities only upper-bound (3)'s total, so if any individual (3) were strict, S<final bound. Therefore for each distinct pair, |y_i−y_j|²/q_ij∈{2,4}, or since q_ij=1, g_ij∈{0,−1}. The vectors are six distinct unit vectors, any pair orthogonal or antipodal. Distinct one-dimensional lines supporting these vectors are mutually orthogonal; at most three lines fit in R³, and each supports at most two unit vectors. Six vectors force exactly three mutually orthogonal lines and both signs on each. This is exactly the centered regular octahedron. Conversely, this set has twelve distances √2 and three distances 2, reaching the bound. Rescaling proves full equality characterization of (1). No translation of arbitrary y is needed since the bound is in terms of their norms about the given origin.

## 5. Convert distance inequality to literal angular objective

For any distinct x_i define gradient-like G_i=Σ_{j≠i}U(x_i−x_j), and G=(G_1,...,G_6) in the Euclidean product space. Expanding the six squared sums gives the exact identity
  ||G||² = Σ_i |G_i|² = 30+2F_6(x).                          (8)
Each squared unit vector contributes 1 (30 ordered pairs); at each vertex each unordered pair of other points contributes 2 times its angle cosine. Sign reversal of outgoing vectors does not change the dot product. This is the actual objective, not a stand-in.

For any Y=(y_1,...,y_6), regrouping ordered pairs by unordered pairs yields
  <G,Y> = Σ_{i<j} U(x_i−x_j)·(y_i−y_j) ≤ Σ_{i<j}|y_i−y_j|
         ≤ ((6+12√2)/√6) ||Y||
by (1). If G=0 the required norm bound is automatic; otherwise take Y=G and divide by ||G||. Thus
  ||G||² ≤ (6+12√2)²/6 = 54+24√2.
Combining (8) proves F_6≤12+12√2=12(1+√2).

For the actual centered unit octahedron x_i∈{±e_1,±e_2,±e_3}, the opposite vertex contributes x_i to G_i, and the four orthogonal ones contribute total 4x_i/√2, so G_i=(1+2√2)x_i. Then (8) attains the bound. Translation, rotation/reflection, positive dilation, and relabeling preserve it.

For uniqueness at the angular maximum, ||G||²=(6+12√2)²/6>0. Take Y=G above. Equality throughout implies S(Y) attains (1), hence normalized G is a centered regular octahedron. Furthermore each pair term U(x_i−x_j)·(G_i−G_j)≤|G_i−G_j| is individually saturated: all pair defects are nonnegative and total zero. The G_i are distinct, so x_i−x_j = λ_ij (G_i−G_j) for some λ_ij>0. Every triple of G vertices is noncollinear (a line intersects the sphere in at most two distinct points). For any such triple, add the three oriented chord equations. Independence of two edge directions forces all three λ equal. Fix indices 1 and 2, use every triple containing both to make all λ_1i equal to λ_12; then triples containing index1 prove every λ_ij equals the same positive λ. Thus x_i=t+λ G_i for one translation t, proving x is a regular octahedron up to similarity and relabeling. This establishes the whole 2005 C6 conjecture, including the geometry and stronger uniqueness.
