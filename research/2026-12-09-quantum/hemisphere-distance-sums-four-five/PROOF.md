# An elementary global proof of the four- and five-point hemisphere distance inequalities

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Independent analytic proof reviewed in two mathematical audits; four-point theorem is previously known and first-solve status of the five-point theorem is not verified. Native Lean verification is pending.

## 1. Exact original question and prior-art status
Yaochen Xu, Zhenbing Zeng, Jian Lu, Yuzheng Wang, Liangyu Chen, “Local critical analysis of inequalities related to the sum of distances between n points on the unit hemisphere for n=4,5,” Annals of Mathematics and Artificial Intelligence 91 (2023), 865–898, DOI 10.1007/s10472-023-09880-z, https://link.springer.com/article/10.1007/s10472-023-09880-z. The authors' abstract explicitly proposes the maximum 4+4√2 for n=4 and 5√(5+2√5) for n=5, with equality at the regular square/pentagon in the equator, and discusses local critical analysis and a finite-subdivision computational strategy. The primary published first page is available as a publisher preview via https://www.researchgate.net/publication/372162030_Local_critical_analysis_of_inequalities_related_to_the_sum_of_distances_between_n_points_on_the_unit_hemisphere_for_n45documentclass12ptminimal_usepackageamsmath_usepackageamsfonts_u . It explicitly defines the closed unit hemisphere as S²_{≥0}={(x,y,z):x²+y²+z²=1,z≥0}, p.865 §1. Thus the question concerns ordinary Euclidean chord distances between four or five points in R³ with a fixed common closed hemisphere, not spherical geodesic distances nor all higher dimensions. Points may coincide for the inequality; equality distinct.

Earlier complete n=4 machine-assisted proof: Zhenbing Zeng, Jian Lu, Yaochen Xu, Yuzheng Wang, “Maximizing the Sum of the Distances between Four Points on the Unit Hemisphere,” EPTCS 352 (2021), 27–40, arXiv:2201.00535, https://arxiv.org/pdf/2201.00535 . Their Theorems 1+2 complete global n4 proof via subdivision and local symbolic computation; their 2021 §1 explicitly describes failed direct stationary elimination and numerical experiments. This is prior work and credited. Related Chinese Annals 2023 computational paper by Wang–Leng–Zeng (DOI 10.16205/j.cnki.cama.2023.0029) specifically assumes three points equatorial in its abstract, so is not asserted as an independent arbitrary-n4 proof. The unconstrained five-point full-sphere maximum is a triangular bipyramid, not the present question (Hou–Shao 2011, also independently credited/considered elsewhere).

For n=5, 2023 abstract states local optimality and a computational strategy that can verify the remaining region, but its exact completion of n5 global numerical checking is **not established from the accessible abstract/first page alone**. Its availability note says Section5 numerical code is reference [17], specifically the existing n4 Maple program (EasyChair 6349); this suggests only n4 global computation, but is not proof. The full 34-page article is subscription-only in accessible sources; do not assert n5 was definitely still open in 2023 without full text. Targeted title/DOI, maximum five-point hemisphere/pentagon inequality, 2024–2026 papers and Conjectures.io/Palomar/Delphi/Hexagon/LTS etc. found no later exact proof or earlier short analytic argument. Priority provisional, particularly n5 numerical status. The present contribution is a self-contained, computation-free global theorem and uniqueness in only a few lines of moment algebra, covering **both entire proposed inequalities**, irrespective of previous computational status. No claim that this is the first proof of n4. No claim of new open-problem resolution for n5 until prior completion is verified.

## 2. The theorem
For any x_1,…,x_n∈R³ with ||x_i||=1 and one common hemisphere normal w satisfying w·x_i≥0, where n=4 or n=5,

Σ_{i<j} ||x_i−x_j|| ≤
  4+4√2, if n=4;
  5√(5+2√5), if n=5.

Equality in the stated hemisphere occurs exactly at its equatorial regular n-gon (up to rotation/reflection and relabeling). No restriction on rank, pair distinctness, centroid, or number of equatorial points is needed. In particular, this is the full global question for n=5, not merely a local analysis or a boundary conditional.

### 3. A hemisphere moment inequality
Rotate so w=e3 and write x_i=(p_i,z_i), p_i∈R², 0≤z_i≤1, ||p_i||²=1−z_i². Let
M_r=Σ_i x_i^{⊗r}, r=1,2,3,
where the Euclidean tensor inner product is the product on pure tensors. For r=2, M_2=Σ_i x_i x_i^T is a symmetric 3×3 matrix, and its tensor norm is the Frobenius norm. Put
Z=Σ z_i, H=Σ z_i², Q=Σ z_i⁴, C=Σ_{i<j} z_i z_j, B=Σ z_i p_i.
Thus Z²=H+2C and ||M_1||²≥Z².

Let A=Σ p_i p_i^T. Block coordinates give exactly
||M_2||_F²=||A||_F²+H²+2||B||².
By the two-dimensional trace/Frobenius inequality, ||A||_F²≥(tr A)²/2=(n−H)²/2. Also ||p_i||≤1 and all z_i≥0 imply
||B||²=Σ z_i²||p_i||²+2Σ_{i<j} z_i z_j(p_i·p_j)
 ≥ H−Q−2C.
This bound may be negative but remains correct, and no direction choice is needed.

Let n≥4 and r_0=n−3/2. Combine:
r_0 Z²+||M_2||²−n²/2
≥ r_0(H+2C)−nH+(3/2)H²+2(H−Q−2C)
= H/2+(2n−7)C+(3/2)H²−2Q
≥ (H−Q)/2+(2n−7)C ≥0.
The last inequalities use H²≥Q and z_i⁴≤z_i². This proves, for every n≥4,
||M_2||²+(n−3/2)||M_1||² ≥ n²/2.   (1)
More precisely with ||M_1||²≥Z², for any α≥(n−3/2)β, β≥0, γ≥0,
α||M_1||²+β||M_2||²+γ||M_3||²
≥ β n²/2 + [α−(n−3/2)β]Z².   (2)
In particular if the coefficient in brackets is strictly positive, equality in the weaker lower bound β n²/2 forces all z_i=0. This is the crucial global hemisphere constraint, which avoids computational localization or any case split by boundary points.

### 4. A cubic upper majorant of the distance kernel
For t∈[−1,1], f(t)=√(2−2t). For two distinct nodes a,b∈[−1,1), define the Hermite cubic P matching f and f' at both a,b. The fourth derivative is
f''''(t)=−15(2−2t)^{−7/2} ≤ −15/128 on [−1,1).
By the ordinary Hermite interpolation remainder (repeated-node Rolle theorem), for t<1 not equal a,b,
f(t)−P(t) = f''''(ξ)(t−a)²(t−b)²/4!
 ≤ −(5/1024)(t−a)²(t−b)².
The bound holds at the nodes by equality and at t=1 by continuity. Thus P≥f on the entire interval, with equality precisely at a,b. This includes b=−1, because f smooth in a neighborhood of −1. It also explicitly handles coincident points at t=1.

Write P(t)=c−αt−βt²−γt³. If α>(n−3/2)β>0 and γ≥0, the moment bound gives a global sharp upper estimate for any configuration whose pairwise cosines lie at these nodes and whose first and third moments vanish and second moment norm²=n²/2. Indeed for t_ij=x_i·x_j,
Σ_{i<j} t_ij^r = (||M_r||²−n)/2 for r=1,2,3, since diagonal inner products are 1.
Therefore
F:=Σ_{i<j} f(t_ij)
≤ C(n,2)c + n(α+β+γ)/2 − [α||M_1||²+β||M_2||²+γ||M_3||²]/2
≤ C(n,2)c + n(α+β+γ)/2 − β n²/4.   (3)
There is a strictly positive subtracted height penalty [α−(n−3/2)β] Z²/2 unless all points equatorial. No third-moment estimate beyond its nonnegativity is required.

### 5. Five points: exact Hermite coefficients
Put s=√5, a=(s−1)/4=cos(2π/5), b=−(s+1)/4=cos(4π/5), and u=√((5−s)/2)>0, v=√((5+s)/2)>0. These are the short/long pentagon chords, with uv=s and v/u=(1+s)/2. In the Hermite cubic above,
c=(1+7s)/(10u),
α=11(3−s)/(10u),
β=(9s−19)/(5u),
γ=(10s−22)/(5u).
For complete algebra verification, set R(t)=uP(t). Its coefficients in degrees 0,1,2,3 are
r0=(1+7s)/10, r1=(11s−33)/10, r2=(19−9s)/5, r3=(22−10s)/5.
They satisfy R(a)=u²=(5−s)/2, R(b)=s=uv, R'(a)=−1, R'(b)=−u/v=(1−s)/2. This follows by substitution using s²=5, or by noting a+b=−1/2, a−b=s/2; the derivative difference determines 2r2−3r3/2, the derivative-average minus secant determines r3(a−b)²/2, then R'(a) and R(a) determine r1,r0. Thus these are precisely the interpolation coefficients.

All required signs are exact:
- α>0 because 3>√5.
- β>0 because 81·5=405>19²=361.
- γ>0 because 100·5=500>22²=484.
- α−(7/2)β=(83−37s)/(5u)>0 since 83²=6889>37²·5=6845.

The regular equatorial pentagon x_j=(cos(2πj/5),sin(2πj/5),0), j=0,…,4 has exactly five pairs each of inner products a and b. Its M_1=0 by roots of unity, M_2=diag(5/2,5/2,0), and M_3=0 because each product of three cos/sin factors is a linear combination of Fourier frequencies ±1,±3, none divisible by 5. Thus equality holds in all steps of (3). Its F=5(u+v)=5√(5+2√5). This proves the upper bound without needing to evaluate the right-hand side of (3) separately.

For any configuration attaining equality, (2) and strict α−(7/2)β require Z=0 and hence every z_i=0. Since every nonnegative majorant difference in (3) must vanish, each t_ij is a or b. Fix the first point on equator at angular coordinate 0 (rotate within equator). The only possible four other directions are at angular differences ±2π/5 and ±4π/5; no pair can coincide because t=1 is neither node. Therefore they fill these four distinct slots and the configuration is the regular equatorial pentagon. This is uniqueness for all configurations including possible degenerate starting sets.

### 6. Four points: same short proof (new simplification, known theorem credited)
Use nodes a=0,b=−1. The Hermite coefficients are
c=√2, α=1/√2,
β=4√2−11/2, γ=5/√2−7/2.
Direct substitution: P(0)=√2, P'(0)=−1/√2, P(−1)=2, P'(−1)=−1/2. β>0 follows 32>121/4, γ>0 follows 25/2>49/4, and α−(5/2)β=(55−38√2)/4>0 since 55²=3025>38²·2=2888. Apply (3) with n=4. Regular equatorial square has M1=M3=0 by antipodal pairs, M2=diag(2,2,0), and 4 pairs of t=0, 2 pairs of t=−1. It achieves 4√2+4. Equality forces all z=0 and per-pair t∈{0,−1}; fixing first point leaves exactly three distinct angles ±π/2 and π. Thus unique regular square. This furnishes a completely analytic simplification of the known global result, not a separate newly solved conjecture.

### 7. Scope notes
The inequality (1) proves an explicit height penalty and is independent of n4/n5 pair structure. The regular polygon argument is special to these two cases because there are only two inner-product nodes and first/third moments vanish. We make no claim for n≥6 (in fact the analogous regular-equatorial-hexagon claim is false: north pole plus regular equatorial pentagon gives 5√(5+2√5)+5√2, larger than the regular equatorial hexagon sum). This does not affect the original n4/n5 question. We also do not claim the unrestricted full-sphere n5 problem, nor the larger sphere geometry of earlier papers.

End of proof.

### Supplement: an even simpler radical-free certificate for the majorant
This independently verifies §4–6 without Hermite remainder or calculus, and is useful as a native algebraic proof core. Given any distinct positive chord nodes u,v, put L=u+v, M=uv and A=1/(2L³M)>0. Define
γ=8A,
β=4A(2L²−3M−6),
α=2A(L⁴−L²M+3M²−8L²+12M+12),
c=α+β+γ+A M²(L²+M).
Set P(t)=c−αt−βt²−γt³. Direct polynomial expansion gives for every real y
P(1−y²/2)−y = A (y−u)²(y−v)² [y²+2Ly+L²+M].   (4')
Indeed (y−u)²(y−v)²=(y²−Ly+M)². Multiplying by the bracket makes the odd coefficients y^5,y^3 vanish and y coefficient −2L³M; multiplying by A makes that coefficient −1. The even coefficients in degrees 6,4,2,0 are respectively A, A(−2L²+3M), A(L⁴−L²M+3M²), A M²(L²+M), exactly matching the left-hand side by the definitions. For y=f(t)=√(2−2t)≥0, the bracket is (y+L)²+M>0. Thus P(t)≥f(t) with equality if and only if y=u or v, including endpoints t=1 and t=−1. This polynomial is the Hermite cubic when t nodes are a=1−u²/2, b=1−v²/2; differentiating at roots or uniqueness gives the same coefficient formulas. No analytic approximation is used.

For regular pentagon, L²=5+2s,M=s,s=√5>2. Substitute:
β=4A(4+s)>0, α=2A(22+11s)>0, γ=8A>0,
α−(7/2)β=2A(4s−6)>0.
For regular square, u=√2,v=2,L²=6+4s,M=2s,s=√2>0:
β=4A(6+2s)>0, α=2A(40+28s)>0, γ=8A>0,
α−(5/2)β=2A(10+18s)>0.
These are the exact sign conditions needed in (2)–(3). This alternative is shorter and stronger than requiring a smooth interpolation remainder.
