# The five-point angular-energy conjecture: the unique symmetric triangular bipyramid

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Released 9 December 2026.** Mathematical proof independently audited twice; novelty is provisional, not externally peer reviewed. Native Lean verification is pending.

**Abstract.** We prove Amaury Mouchet's 2005 conjecture C5: among all five distinct points in three-dimensional Euclidean space, the sum of the three angle cosines in each of their ten triangles has its exact conjectured maximum at a symmetric triangular bipyramid with a specific algebraic apex height. This is an unrestricted global result, including configurations with unequal radii and degeneracies of some triangles; equality characterizes the conjectured configuration up to similarities and relabeling. The proof converts the angular objective to a sharp sum-of-distances inequality, uses an affine dependence among five points in dimension three, and establishes a rational inequality by a degree-four polynomial majorant and sharp fourth-moment inequality.

## Original statement and historical context

T. K. Rebane, “Energy of a system of gravitating bosons,” *Soviet Physics JETP* **72** (1991), 924–929 ([paper](https://jetp.ras.ru/cgi-bin/dn/e_072_06_0924.pdf)), studied the angular objective as a geometric route to ground-state-energy bounds. Amaury Mouchet explicitly posed the five-point conjecture as C5 in “Upper and lower bounds for an eigenvalue associated with a positive eigenvector,” [arXiv:math/0505541](https://arxiv.org/abs/math/0505541) (2005), *Journal of Mathematical Physics* **47** (2006), 022109, [DOI 10.1063/1.2168124](https://doi.org/10.1063/1.2168124), §4, p. 11, Conjecture 1, eq. (22) and Remark 2. The domain is five distinct points anywhere in ℝ³, and the objective F₅ is the sum of the three angle cosines in all ten unordered triangles. The conjectured maximizer is the symmetric triangular bipyramid of equilateral base side 1 and apex height h₀, the greatest real root of

    9h⁴ − 6h³ + 3h² − 2h + 1/3 = 0.

The conjectured value is

    9/2 + 6(h₀+1)/√(h₀²+1/3) − 1/(h₀²+1/3).

Remark 2 identifies this root with the radical expression (22). We prove the exact claim and its stronger uniqueness version.

Mouchet also presented the angular-energy problem and numerical optimization in “Bounding the ground-state energy of a many-body system with the differential method,” [arXiv:nucl-th/0506069](https://arxiv.org/abs/nucl-th/0506069) (2005), *Nuclear Physics A* **765** (2006), 319–341, [DOI 10.1016/j.nuclphysa.2005.10.015](https://doi.org/10.1016/j.nuclphysa.2005.10.015), §3.1. Jean-Baptiste Hiriart-Urruty independently restated C5 in “A new series of conjectures and open questions in optimization and matrix analysis,” *ESAIM COCV* **15** (2009), 454–470, [paper](https://www.numdam.org/item/COCV_2009__15_2_454_0.pdf), Problem 4, pp. 458–459. Rebane revisited numerical optimization in “Energy bounds for a system of gravitating bosons,” *Theoretical and Mathematical Physics* **162** (2010), 347–351, [DOI 10.1007/s11232-010-0027-1](https://doi.org/10.1007/s11232-010-0027-1), [Russian original](https://www.mathnet.ru/links/c1e5e8abc17bcc69d1026a6285e9d13c/tmf6479.pdf), eq. (16), Fig. 1. Jinze Zhao's Oct. 2026 [arXiv:2610.03207](https://arxiv.org/abs/2610.03207) disproves the separate C8 claim and explicitly leaves C5 unaffected. Fixed-sphere pair-energy problems, including the classical five-point Thomson or Riesz problems, do not impose or optimize the same unrestricted angular objective. A targeted literature search has not located a prior unrestricted proof of C5; this is not an exhaustive priority assertion.

## 1. An exact five-variable rational inequality

Let u_1,...,u_5 be real, Σu_i=0, Σu_i²=1. Set
  a=√(3/10), b=√(2/15), u*=(a,a,−b,−b,−b).
Then 2a=3b, ab=1/5 and ||u*||=1. We prove, for EVERY 0<t<1,
  K_t(u):=Σ_{i<j} 1/(1−t u_i u_j) ≤ K_t(u*),                 (1)
with equality iff u is a permutation of u* or −u*. This will give the exact C5 bound at one explicitly chosen t.

### 1.1. Product range and quartic majorant

For any pair put z=u_i u_j. By 2|u_i u_j|≤u_i²+u_j²≤1, z≥−1/2. If z>0, the sum of the other three variables is −(u_i+u_j), so Cauchy gives
  1 ≥ u_i²+u_j²+(u_i+u_j)²/3 ≥ 2z+4z/3 = (10/3)z.
Thus z≤3/10 in all cases. In particular 1−tz>0.

The three pair values for u* are 3/10 (one pair), 2/15 (three pairs), and −1/5 (six pairs). For the rational function f_t(z)=1/(1−tz), define
  R(z)=(z−3/10)(z+1/5)²(z−2/15)²,
  α=1/R(1/t)>0,
  P(z)=(1−α R(z))/(1−tz).
The numerator vanishes at 1/t, so P is exactly a polynomial of degree four. On the whole allowed interval R(z)≤0, therefore P(z)≥f_t(z), with equality at every pair value of u*. Write P(z)=c_0+c_1 z+c_2 z²+c_3 z³+c_4 z⁴. Expanding
  R(z)=z⁵−z⁴/6−(4/45)z³+z²/90+(2/1125)z−2/9375
and comparing the highest coefficients in (1−tz)P(z)=1−αR(z) gives
  c_4=α/t>0,
  c_3/c_4=1/t−1/6,
  c_2/c_4=1/t²−1/(6t)−4/45.                               (2)

### 1.2. Sharp minimum fourth moment on the mean-zero unit sphere

We need the elementary exact inequality Σu_i⁴≥7/30, with equality only at ±u* up to permutation. Here is a self-contained proof.

The domain is a compact sphere in the mean-zero subspace, so the quartic has a minimum. The gradients of the two constraints are independent at every such u since u is nonzero and orthogonal to the all-ones vector. Thus there are real λ,μ such that each coordinate satisfies
  4u_i³−2μ u_i−λ=0.
There are at most three distinct real values. At a minimum with three distinct levels r<s<v, these are the three distinct roots of this cubic, so r+s+v=0 and
  12s²−2μ=4(s−r)(s−v)<0.
The middle level s occurs at most once: if equal coordinates i,j both have value s, the tangent vector e_i−e_j obeys Σv_i=0 and u·v=0, and the constrained second variation is (12s²−2μ)||v||²<0. Explicitly the curve (u+εv)/sqrt(1+ε²||v||²) remains feasible, and its quartic second derivative gives precisely this quadratic expression (dotting the Lagrange equations with u gives μ=2Σu_i⁴). Hence the middle level is a singleton.

If three levels have outer multiplicities m,n≥1 with m+n=4, then mean zero and root sum zero imply
  (m−1)r+(n−1)v=0.
For (m,n)=(1,3) this forces v=0, impossible because r<s<v and r+s+v=0. For (3,1) likewise r=0 impossible. Thus (m,n)=(2,2), r+v=0, s=0; norm gives r=−1/2, v=1/2 and quartic =1/4.

If just two levels, mean zero means opposite signs, with counts k,l>0, k+l=5, and squared levels l/(5k), k/(5l). The quartic is l²/(25k)+k²/(25l): 13/20 for {k,l}={1,4}, 7/30 for {2,3}. One level is impossible. Thus the global minimum is 7/30 and equality forces exactly ±u*. This also covers zero coordinates (three-level case).

### 1.3. Control the elementary symmetric polynomials

Let e_j denote the elementary symmetric functions of the five u_i and m_j=Σ_i u_i^j their power sums. We have e_1=m_1=0, m_2=1, e_2=−1/2. Newton identities give
  m_3=3e_3,
  m_4=1/2−4e_4,
  m_5=(5/2)e_3+5e_5,
  m_6=1/4−3e_4+3e_3²,
  m_8=1/8−2e_4+4e_4²+4e_3²+8e_3e_5.
For verification, m_3,m_4,m_5 follow the Newton identities up to degree five; for k>5 use the common root equation
  u_i⁵−(1/2)u_i³−e_3u_i²+e_4u_i−e_5=0
to obtain m_k=m_{k−2}/2+e_3 m_{k−3}−e_4 m_{k−4}+e_5 m_{k−5}; substituting k=6,8 gives the displayed formulas.

Put T_d=Σ_{1≤i<j≤5}(u_i u_j)^d. Squaring m_d gives T_d=(m_d²−m_{2d})/2. In particular
  T_1=−1/2,
  T_2=1/4+2e_4,
  T_3=−1/8+(3/2)e_4+3e_3²,
  T_4=1/16−e_4+6e_4²−2e_3²−4e_3e_5.
Therefore
  Σ_{i<j}P(u_i u_j)= constant + A e_4+B e_3²+C e_4²−D e_3e_5,              (3)
where the constant is independent of u, and
  A=2c_2+(3/2)c_3−c_4,
  B=3c_3−2c_4,
  C=6c_4,
  D=4c_4.
Equation (2) with 0<t<1 gives B>0 and C,D>0.

Write δ=1/15−e_4≥0 from m_4≥7/30. Since m_4≤(Σu_i²)²=1, also e_4≥−1/8. At u*, e_4*=1/15, e_3*=a/9>0 and (e_3*)²=1/270, e_5*=−a² b³=−(6/25)e_3*. The e_3 value follows m_3*=2a³−3b³=2a(a²−b²)=a/3. The e_5 ratio follows 9a b³=9(ab)b²=6/25.

By Cauchy,
  m_3²=[Σu_i(u_i²−1/5)]² ≤ (Σu_i²)Σ(u_i²−1/5)² = m_4−1/5.
Thus
  e_3² ≤ 1/270+(4/9)δ.                                         (4)

Also |e_5|≤|e_5*|: if some u_i=0 it is trivial. Otherwise let positive and negative counts be k,l≥1, k+l=5, and let T be the common sum of the positive coordinates and of absolute values of the negative ones. Cauchy gives 1≥T²/k+T²/l, i.e. T²≤kl/5. AM–GM separately within the sign groups yields
  |e_5| ≤ (T/k)^k(T/l)^l ≤ (kl/5)^(5/2)/(k^k l^l).
For {k,l}={2,3}, this is exactly |e_5*|. For {1,4} its square is 1/200000, strictly smaller than |e_5*|²=2/9375. Therefore the global bound holds. Taking square roots of (4), using concavity sqrt(x+d)≤sqrt(x)+d/(2sqrt(x)) at x=(e_3*)²>0, yields
  −e_3e_5 ≤ |e_3||e_5*|
    ≤ e_3*|e_5*| + (2|e_5*|/(9e_3*)) δ
    = 1/1125 + (4/75) δ.                                     (5)
Finally, e_4≥−1/8 implies
  e_4²−(e_4*)² = −δ(e_4+1/15) ≤ (7/120)δ.                   (6)

### 1.4. Finish rational maximum, all t

Subtract (3) evaluated at u* from (3) at u. Using (4)–(6), and positivity of B,C,D, gives an upper bound
  [−A+(4/9)B+(7/120)C+(4/75)D]δ.
The negative of this bracket is
  A−(4/9)B−(7/120)C−(4/75)D
    = 2c_2 + c_3/6 − (607/900)c_4 >0.
Indeed setting x=1/t>1 in (2), c_3/c_4=x−1/6>5/6 and c_2/c_4=x²−x/6−4/45>1−1/6−4/45=67/90, so the displayed coefficient divided by c_4 is greater than 134/90 +5/36−607/900>0. (The exact lower numerator with denominator900 is 1340+125−607=858>0.)

It follows ΣP(u_i u_j)≤ΣP(u_i* u_j*), with strict inequality if δ>0. The latter polynomial sum is K_t(u*) by exact interpolation, while the former majorizes K_t(u). This proves (1), including its equality characterization from δ=0 and the sharp quartic minimum. No numerical optimization, Sturm tests, or approximate inequalities.

## 2. Distance-sum duality for five points with arbitrary radii

For arbitrary y_1,...,y_5∈R³, write S(y)=Σ_{i<j}|y_i−y_j| and ||y||²=Σ_i|y_i|² in the product Euclidean space. Translating to centroid zero preserves S and weakly decreases ||y||², with equality iff originally centered. Thus it suffices to bound centered y.

For any centered y (coincident vectors allowed), consider the linear map R⁵→R³, u↦Σu_i y_i. Its restriction to the 4-dimensional mean-zero subspace has a nonzero kernel. Select a unit kernel vector u with Σu_i=0 and Σu_i y_i=0. For squared distances d_ij²=|y_i−y_j|², expansion gives
  Σ_{i<j}d_ij²=5 Σ_i|y_i|²,
  Σ_{i<j}u_i u_j d_ij²=−|Σ_i u_i y_i|²=0.
The first identity uses centering, the second uses Σu_i=0. For any t∈(0,1), w_ij=1−t u_i u_j>0 by §1.1, so Σw_ij d_ij²=5||y||². By ordinary weighted Cauchy and (1),
  S(y)²=(Σ_{i<j} sqrt(w_ij)d_ij · 1/sqrt(w_ij))²
    ≤ 5||y||² K_t(u) ≤ 5||y||² K_t(u*).                     (7)
This bound holds for arbitrary y, because centering only decreases its squared norm.

## 3. Exact parameter and sharp attainment of distance inequality

Let h be the greatest real root of the quartic specified in original Remark 2. It is characterized by
  1/2 < h < 3/5,   L=√(h²+1/3),   (3h−1)L=h.                 (8)
For rigor, on h≥1/3 let g(h)=3h−1−h/√(h²+1/3). Its derivative is 3−(1/3)/(h²+1/3)^(3/2)≥3−9/8>0. At h=1/2, g<0 since L<1, and at h=3/5, g>0 since L>3/4. The intermediate value theorem yields a unique root in (1/2,3/5). Squaring (8) gives exactly the quartic; any greater real root would be >1/3 and satisfy (8) by positive signs, impossible. Hence this is precisely h_0 identified in the original Remark 2, including its radical expression (22).

Let X be the centered triangular bipyramid of equilateral horizontal base side 1, hence circumradius r=1/√3, and apices at (0,0,±h). Its five points are distinct. The cone lengths are L, the two apex distance 2h, and the three base distances 1. The affine-dependence unit u* puts the two positive a entries at the apices, and the three −b entries at the base. Since both groups sum to the zero vector, Σu_i* X_i=0.

Choose exactly
  t=15(2h−1)/(9h−2).
It is positive by h>1/2 and <1 because 21h<13 (indeed h<3/5<13/21). The weights for apex pair, base pair and cross pairs, respectively, are
  w_P=1−(3/10)t= (5/2)/(9h−2),
  w_B=1−(2/15)t=5h/(9h−2),
  w_C=1+(1/5)t=5(3h−1)/(9h−2).
By (8) these obey
  w_P·2h = w_B·1 = w_C·L = 5h/(9h−2).
This is precisely the equality condition in weighted Cauchy (7), because sqrt(w)d proportional to 1/sqrt(w) iff w d is constant. Equality also holds in (1) for u*. Therefore
  S(y)≤K||y|| for every y,   K=√(5 K_t(u*)),
and X attains this sharp bound.

Uniqueness for the distance ratio: any nonzero sharp y has centroid zero because K>0 and centering decreases norm unless already centered. For a chosen affine kernel vector u, equality in (7) forces u a permutation of ±u*, and all w_ij d_ij equal to a positive constant; positivity follows S>0. Thus all distances are proportional to the three corresponding distances of X and y has no coincident points. Two centered Euclidean configurations with proportional pair distances have proportional Gram matrices: for distances squared, subtracting row and column means and adding the overall mean gives −2 times centered Gram. Hence after scaling, the two Gram matrices coincide; an orthogonal map of their spans takes one list to the other, and extends to R³. Thus y is a centered positive dilate of an orthogonal image of X up to relabeling.

## 4. Convert exactly to the literal original angular-energy objective

For any five distinct points x_i in R³, define U(z)=z/|z| when z≠0, U(0)=0, and inward chord vector
  G_i=Σ_{j≠i} U(x_i−x_j).
The original F_5 sums the cosine at each vertex for every unordered triple of distinct points, including collinear triples. Expanding the squared norms gives exactly
  ||G||²=Σ_i|G_i|²=20+2F_5(x).                              (9)
There are 20 ordered unit-vector squares, and each angle cosine appears twice as a cross term; all signs reverse together at each vertex.

For any five test vectors y_i, regroup ordered pairs to obtain
  <G,y>=Σ_{i<j} U(x_i−x_j)·(y_i−y_j) ≤ S(y)≤K||y||.
Choosing y=G (if G=0 the norm bound is automatic) and dividing by ||G|| gives ||G||≤K. Therefore F_5(x)≤(K²−20)/2.

In the actual triangular bipyramid X, direct symmetry gives the apical G vector of magnitude 1+3h/L along its outward axial unit vector, and each base vertex G vector of magnitude √3+2r/L along its outward radial unit vector. The two contributions from the other base points sum radially to √3 because base side lengths are one and the base circumradius is r=1/√3; the two apex contributions cancel axial parts. Accordingly the ratios G_i to the corresponding X_i are
  1/h+3/L (apex),   3+2/L (base),
which coincide by (8), equivalent to 1/h+1/L=3. Hence G=cX for a common positive factor c. Moreover <G,X>=S(X) by the exact pair regrouping. Since X attains S(X)=K||X||, it follows ||G||=K. Thus the original angle objective achieves the upper bound at X.

Expanding its vertex norms gives the exact original conjectured value:
  F_5(X)=(1+3h/L)²+(3/2)(√3+2/(√3 L))²−10
    =9/2+6(h+1)/L−1/L²,
using L²=h²+1/3. This is precisely Mouchet (C5) with h=h_0.

Angular equality uniqueness: At F_5=(K²−20)/2, choose y=G in the dual inequality. Every inequality is saturated, so G is a centered sharp distance configuration, hence a scaled orthogonal image of X up to labels. Each pair term is individually saturated, so, because G_i are distinct,
  x_i−x_j = λ_ij (G_i−G_j),  λ_ij>0.
Every triple of distinct triangular-bipyramid vertices is noncollinear: the three base points form an equilateral triangle; two apices plus a base point are noncollinear; one apex and two base points are noncollinear since the base is horizontal and apex height positive. Thus every triangle of G has two independent chord directions. Summing the three oriented pair equations over any triangle forces its three λ equal. Using all triangles through indices 1 and 2, then all triangles through 1, gives one common λ for every pair. Consequently x_i=v+λG_i, a single translation and positive dilation of that bipyramid. Conversely all similarities and relabelings preserve F_5. This proves the complete original unrestricted C5 conjecture and uniqueness.

## Conclusion

The exact global five-point angular-energy maximum is the value in Mouchet's conjecture C5, attained precisely by the symmetric triangular bipyramid with the specified apex height, modulo similarity and permutation. The proof treats all configurations of distinct points in three-dimensional Euclidean space without symmetry, common-radius, or convexity assumptions.
