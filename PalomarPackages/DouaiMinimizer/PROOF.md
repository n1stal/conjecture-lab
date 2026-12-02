> Companion proof. This document records the earlier result and its original scope. The present package selects the [fixed-dimensional minimizer result](MINIMIZER.md); for the previously selected theorem see the named source modules rather than the current Solution wrapper.

# The sharp universal variance gap for reflexive lattice polytopes

**Jaime Nistal, with Codex**
December 2, 2026

## Result

Let \(P\subset\mathbb R^n\) be a full-dimensional reflexive lattice polytope, with \(n\ge1\). Write its Ehrhart series and its normalized \(h^*\)-variance as

\[
 \sum_{m\ge0}|mP\cap\mathbb Z^n|t^m
 =\frac{\sum_{i=0}^n h^*_i(P)t^i}{(1-t)^{n+1}},
 \qquad
 V_P=\frac{\sum_i h^*_i(P)(i-n/2)^2}{\sum_i h^*_i(P)}.
\]

Put \(r(P)=V_P-n/12\). Let \(s_1=2\) and \(s_{j+1}=1+\prod_{i=1}^j s_i\) be the Sylvester sequence \(2,3,7,43,1807,\ldots\), and set

\[
 S=\sum_{j=1}^\infty s_j^{-2},
 \qquad c_*=\frac{1-S}{12}.
\]

**Theorem.** Every positive-dimensional reflexive lattice polytope satisfies \(r(P)>c_*\), and

\[
 \inf_{P} r(P)=c_*.
\]

The constant is not attained by any individual polytope. Its value is approximately \(0.05149496554046\), strictly between \(0.05149496554\) and \(0.05149496555\). In particular \(r(P)>1/20\) in every dimension.

This answers the question in [Douai, *On the lower bounds of the variance of a reflexive polytope*, Remark 3.13](https://arxiv.org/html/2611.41076v1#S3) (arXiv:2611.41076v1, 30 November 2026) and determines the optimal universal constant asked for there. It implies that the minimum variance excess in each dimension converges to \(c_*\) as the dimension tends to infinity. This companion argument alone does not determine monotonicity. The [main proof of this package](MONOTONICITY.md) adds the arithmetic separation and circuit analysis proving Conjecture 3.12(1). The claim in 3.12(2) concerning the largest-volume polytope in each fixed dimension is still open.

## 1. From geometry to a matrix inequality

For dimension one, the only reflexive interval is \([-1,1]\). Its \(h^*\)-polynomial is \(1+t\), so \(r(P)=1/4-1/12=1/6>c_*\). We may assume \(n\ge2\).

Write the irredundant facet inequalities of \(P\) as
\[
 \langle u_i,x\rangle\le1,
\]
where the \(u_i\) are distinct nonzero primitive lattice vectors. They are precisely the vertices of the polar polytope \(P^\circ\). Reflexivity implies that \(P^\circ\) contains no nonzero interior lattice point. Indeed an interior lattice point has integral scalar product strictly smaller than one against every lattice vertex of \(P\), so all these scalar products are nonpositive; since zero is interior to \(P\), this forces the point to be zero.

Use ordinary coordinate Lebesgue measure for the full-dimensional body and lattice-normalized measure on the affine span of each face. Let \(\mu=n!\operatorname{vol}(P)\), and for a support vector \(h\) let
\[
 F(h)=n!\operatorname{vol}\{x:\langle u_i,x\rangle\le h_i\ \text{for all }i\}.
\]
At \(\mathbf1\), where each \(h_i=1\), define
\[
 a_i=\frac{\partial_i F(\mathbf1)}{n\mu},
 \qquad M_{ij}=\frac{\partial_i\partial_j F(\mathbf1)}
 {n(n-1)\mu}.
\]

The support parameters can be varied near \(\mathbf1\), also for a nonsimple polytope. The first derivatives are facet volumes measured in their saturated affine lattices. Their normalizations give
\[
 a_i>0,\qquad\sum_i a_i=1,\qquad\sum_i a_i u_i=0.
\]
The sum identity follows from homogeneity \(F(th)=t^n F(h)\); the balance identity follows from translation invariance \(F(h+\langle u,\cdot\rangle)=F(h)\).

For \(i\ne j\), denote by \(\ell_{ij}\) the lattice length of the segment joining \(u_i,u_j\), namely the greatest common divisor of the absolute coordinate differences. If their facets meet in a ridge \(R_{ij}\), then
\[
 M_{ij}=\frac{\operatorname{Vol}_{\mathbb Z}(R_{ij})}{\mu\ell_{ij}},
 \qquad \operatorname{Vol}_{\mathbb Z}(R_{ij})=(n-2)!\operatorname{vol}_{\mathrm{sat}}(R_{ij}).
\]
Otherwise \(M_{ij}=0\). For this mixed derivative, take integral unimodular coordinates \((s,t,z)\) in which the two primitive normal forms are \(s\) and \(s-\ell_{ij}t\); such coordinates exist by saturation and the Euclidean algorithm. The Jacobian from \((s,t)\) to the two support heights is \(\ell_{ij}\), giving exactly the factor \(1/\ell_{ij}\). Integration over the remaining \(n-2\) lattice coordinates gives the stated mixed derivative. If the intersection has smaller dimension, its \((n-2)\)-dimensional volume vanishes. If disjoint, it remains absent throughout a sufficiently small perturbation. The Hessian is symmetric, including the diagonal determined by homogeneity, and differentiating Euler's identity gives \(\sum_j M_{ij}=a_i\).

Brunn–Minkowski implies concavity of \(F(h)^{1/n}\): the Minkowski convex combination of two support bodies is contained in the support body at the averaged heights. Twice differentiating this concavity at \(\mathbf1\) gives, for every real vector \(x\),
\[
 x^\top Mx\le(x^\top a)^2.
\]
Thus \(aa^\top-M\) is positive semidefinite. This use of the support-volume Hessian is related to [Izmestiev, *The Colin de Verdière number and graphs of polytopes*](https://arxiv.org/abs/0704.0349).

Finally, the stringy Libgober–Wood formula of [Batyrev and Schaller, *Stringy Chern classes of singular toric varieties and their applications*](https://arxiv.org/abs/1607.04135) specializes to reflexive polytopes as
\[
 12\mu r(P)=
 \sum_{i\ne j,\; R_{ij}\text{ a ridge}}
 \operatorname{Vol}_{\mathbb Z}(R_{ij})\,\ell_{ij}.
\]
The factor here corresponds to **ordered** facet pairs. Equivalently,
\[
 12r(P)=\sum_{i\ne j}M_{ij}\ell_{ij}^2.
 \tag{1}
\]

The accompanying Lean development proves this identity internally using a smooth refinement of the radial fan, ordinary lattice-point enumeration, and the second-order expansion of the resulting rational Ehrhart identity. It does not add the identity as a hypothesis or axiom. The measure-theoretic bridge likewise proves the support derivative and Hessian assertions for the actual finite H/V lattice polytope.

## 2. A residue-class improvement

The classical positivity bound from (1) discards useful divisibility information. Group the normals according to their residues in \((\mathbb Z/2\mathbb Z)^n\). For any nonnegative mass vector \(b\) with total mass one, and for a residue class \(C\), define
\[
 D_C(b)=\max\left(0,\;2\max_{i\in C}b_i-\sum_{i\in C}b_i\right),
 \qquad K(b)=\sum_C D_C(b)^2.
\]
The empty class contributes zero. Each \(D_C\) is the maximum of finitely many linear functions and zero, so \(K\) is convex.

For nonnegative lengths \(h_i\), the smallest possible norm of the sum of vectors of these lengths in a plane is
\[
 \max(0,2\max_i h_i-\sum_i h_i).
\]
The reverse triangle inequality proves the lower bound. For attainability, induct on the lengths. If the old attainable norms form an interval \([p,q]\), adding a vector of length \(h\) gives the continuous image of \([p,q]\times[0,\pi]\) under the law of cosines. Its minimum is the distance of \(h\) from \([p,q]\), maximum \(q+h\); the minimum simplifies to the displayed expression.

For each residue class choose unit vectors \(z_i\) in its own plane so that \(\|\sum_{i\in C}a_i z_i\|=D_C(a)\), taking the planes mutually orthogonal. Then
\[
 \left\|\sum_i a_i z_i\right\|^2=K(a).
\]
For distinct classes \(z_i\cdot z_j=0\), and \(\ell_{ij}\ge1\); for equal classes the coordinate differences are all even, so \(\ell_{ij}\ge2\) and \(1-z_i\cdot z_j\le2\). In both cases \(\ell_{ij}^2\ge1-z_i\cdot z_j\). Applying the positive-semidefinite matrix inequality to each coordinate of the \(z_i\), and using the nonnegative off-diagonal weights and total row sum one, (1) yields
\[
\begin{aligned}
12r(P)&\ge \sum_{ij}M_{ij}(1-z_i\cdot z_j)\\
&=1-\sum_{ij}M_{ij}(z_i\cdot z_j)\\
&\ge1-K(a).
\end{aligned}
\tag{2}
\]
The diagonal terms vanish in the first expression. In addition,
\(K(b)\le\sum_i b_i^2\): in each residue class choose orthogonal unit vectors in a space of sufficiently large dimension for comparison, or use the triangle inequality defining \(D_C\).

## 3. Reduce to simplex supports

Consider the compact polytope of balanced masses
\[
 \mathcal B=\{b:b_i\ge0,\;\sum_i b_i=1,\;\sum_i b_i u_i=0\}.
\]
Every extreme point of \(\mathcal B\) has affinely independent support: otherwise an affine dependence supported there would permit a small nonzero perturbation in both directions while preserving the equations and positivity on the support. Conversely an affinely independent support makes the balancing solution unique on that face.

A finite-dimensional polytope is the convex hull of its finitely many extreme points. This can also be seen directly here: whenever the support is dependent, perturb along a dependence in both directions until one coordinate becomes zero, decompose the original mass as a convex combination of these endpoints, and induct on support size. Thus the convexity of \(K\) reduces the strict upper bound \(K(a)<S\) to proving it for each extreme mass.

Fix an extreme mass. Its positive support has \(d+1\) distinct, affinely independent vertices, \(d\ge1\), which we order so that \(b_1\ge\cdots\ge b_{d+1}>0\). The origin lies in the relative interior of their simplex \(T\). Every point in \(\operatorname{relint}(T)\) lies in the interior of \(P^\circ\): otherwise a supporting hyperplane of \(P^\circ\) passing through it would contain every support vertex (all its convex coefficients are positive), hence zero. Therefore zero is the only lattice point in \(\operatorname{relint}(T)\).

Here is the key arithmetic consequence. If \(q\) is a positive integer and integers \(m_i\ge0\) satisfy
\[
 \sum_i m_i=q-1,\qquad q b_i-m_i>0\quad\text{for all }i,
 \tag{3}
\]
then \(\sum_i(q b_i-m_i)u_i=-\sum_i m_i u_i\) is an integral point of \(\operatorname{relint}(T)\). It must be zero. By uniqueness of the affine coordinates,
\[
 m_i=(q-1)b_i\quad\text{for all }i.
 \tag{4}
\]
In particular \(b_1\le1/2\), by choosing \(q=2,m_1=1\) if the inequality fails. If \(d=1\), both weights equal \(1/2\) and the normals are opposite, hence congruent modulo two; \(K(b)=0<S\).

## 4. A sharp Sylvester bound by integral rounding

Now \(d\ge2\). Put \(g_i=1/s_i\); the defining recursion gives
\[
 \sum_{i=1}^k g_i=1-\frac1{H_k},
 \qquad H_k=\prod_{i=1}^k s_i=s_{k+1}-1.
 \tag{5}
\]
We prove \(K(b)<S\) by induction on the number of initial coordinate bounds \(b_i\le g_i\). The first is already proved.

Suppose \(1\le k\le d\) and these bounds hold up to \(k\). Let \(H=H_k\), \(R=1/H\). If any \(j\le k\) has
\[
 b_j\le \frac{H g_j}{H+1},
 \tag{6}
\]
there is a decisive strict deficit. For \(k=1\), this gives \(b_1\le1/3\), hence \(\sum_i b_i^2\le1/3<S\). For \(k\ge2\), use the model vector
\[
 B=(g_1,\ldots,g_k,R,0,\ldots,0)
\]
of the same length as \(b\). It is sorted and has total mass one. It majorizes \(b\): the first \(k\) partial sums dominate by the coordinate bounds, later ones equal one. Write \(\delta_l=\sum_{i\le l}(B_i-b_i)\ge0\). Condition (6) implies \(\delta_j\ge g_j/(H+1)\ge g_k/(H+1)\). By summation by parts,
\[
 \|B\|^2-\|b\|^2
 =\sum_{l=1}^{d}\delta_l\left(B_l-B_{l+1}+b_l-b_{l+1}\right).
 \tag{7}
\]
The smallest gap of \(B_l-B_{l+1}\) for \(l\le k\) is \(g_k-R\): this is immediate at \(k=2\); afterwards the recursion yields \(s_{l+1}\ge2s_l\) for \(l\ge2\), and the first gap is \(1/6\). Consequently
\[
 \|B\|^2-\|b\|^2\ge\frac{(g_k-R)g_k}{H+1}
 >R^2-\frac1{(H+1)^2}>\|B\|^2-S.
\]
For the strict middle inequality put \(L=s_k-1\ge2\), so \(H=L(L+1)\). After multiplying by positive denominators, the inequality is \(L(L-1)(H+1)>2H+1\), which follows from \(L(L-1)\ge2\). The final inequality follows since \(S\) contains the first \(k\) squares, the next square \(1/(H+1)^2\), and further positive terms. Thus in this branch \(K(b)\le\|b\|^2<S\).

Otherwise all \(i\le k\) satisfy \((H+1)b_i>H g_i\). If also \(b_{k+1}>1/(H+1)\), set \(q=H+1\), \(m_i=H/s_i\) for \(i\le k\), \(m_{k+1}=1\), and other \(m_i=0\). The numbers are integral and (5) gives \(\sum m_i=H=q-1\). All inequalities in (3) hold. Equation (4) follows.

For \(k<d\), at least one positive component has \(m_i=0\), a contradiction. Hence \(b_{k+1}\le g_{k+1}\), and the induction advances. For \(k=d\), the last component is at least \(R>1/(H+1)\) by the total mass equation, so the same rounding argument forces the exact greedy vector
\[
 b=(g_1,\ldots,g_d,1/H).
\]

It remains to handle this vector; its squared norm alone is slightly too large. The balancing equation multiplied by \(H\) is an integral relation. Since \(s_1=2\) and each later \(s_i\) is odd, the only odd coefficients in the relation are \(H/s_1\) and \(1\), for the first and last support vertices. These vertices are therefore in the same residue class modulo two. Choose their corresponding unit vectors in opposite directions and all other vectors orthogonal to them and to each other, as a comparison for the least resultant norm in each residue class. We obtain
\[
 K(b)\le\sum_i b_i^2-2b_1 b_{d+1}
 =\sum_{i=1}^d s_i^{-2}+H^{-2}-H^{-1}<S.
\]
This completes the proof \(K(b)<S\) for every extreme mass. Convexity and finiteness give \(K(a)<S\), and (2) proves \(r(P)>c_*\).

This rounding proof requires no classification or volume estimate for lattice simplices and no unproved barycentric inequality.

## 5. Optimality

For each \(n\ge2\), set \(K=\prod_{j<n}s_j=s_n-1\) and \(D=2K\). Let \(d_j=s_j\) for \(1\le j<n\), and \(d_n=D\). Use the explicit shifted intercept simplex
\[
 P_n=\operatorname{conv}(0,d_1e_1,\ldots,d_ne_n)-\mathbf1.
\]

Its facet description consists of the lower normals \(-e_j\) and the upper normal \(U=(D/d_1,\ldots,D/d_n)\). These are integral and every support height is one because (5) gives
\(\sum_{j=1}^n D/d_j=D-1\). The origin lies strictly inside all facets, so this is a full-dimensional reflexive lattice simplex.

For its support parameters \(h\), put \(a_{-e_j}=1/d_j\), \(a_U=1/D\), and \(L=\sum_i a_i h_i\). The sum of the weights is one. Taking translation vector \(w_j=L-h_{-e_j}\) gives
\[
 h_i=L+\langle u_i,w\rangle
\]
for every normal, including \(U\) by the relation \(\sum_j D/d_j=D-1\). Thus near \(\mathbf1\) the perturbed body is exactly \(w+LP_n\), and its normalized volume is \(\mu L^n\). In particular \(M_{ij}=a_i a_j\).

Each pair of distinct lower normals has lattice length one. The pair \(U,-e_j\) has lattice length one for \(j<n\) because their last coordinate difference is \(1\). For \(U,-e_n\) it has lattice length two: the last coordinate difference is two and all other differences \(D/d_j\) are even. These are all pairs, and in a simplex every pair of facets meets in a ridge. The ordered off-diagonal sum of (1) therefore gives
\[
\begin{aligned}
 12r(P_n)
 &=1-\sum_i a_i^2+2(4-1)D^{-2}\\
 &=1-\sum_{j<n}s_j^{-2}-2D^{-2}+6D^{-2}\\
 &=1-\sum_{j<n}s_j^{-2}+K^{-2}.
\end{aligned}
\]
As \(n\to\infty\), \(K\to\infty\) and the finite sum tends to \(S\). Thus \(r(P_n)\to c_*\), proving optimality and nonattainment. The simplex family is the familiar Sylvester-intercept family; see, for example, [Averkov, Krümpelmann and Nill, *Largest integral simplices with one interior integral point: Solution of Hensley's conjecture and related results*](https://arxiv.org/abs/1309.7967). The new claim here is the rigorous variance lower bound and its limiting sharpness, rather than the prior simplex construction itself.

The fixed-dimensional infimum is squeezed between this universal lower bound and the displayed simplex value in each dimension. Consequently these infima converge to the same constant without a monotonicity assumption (see `DouaiSharp.dimension_infimum_limit`).

## 6. Formal verification and scope

The Lean formulation starts with finite integral vertex and support-normal sets that specify exactly the same convex body, with normal heights equal to one. The ordinary lattice counts of all nonnegative integer dilates determine the polynomial \(H=h^*_P\); neither an abstract variance value nor the geometric identities above are supplied as assumptions. The development proves existence and uniqueness of \(H\), the degree bound \(\deg H\le n\), and the first moment centered at \(n/2\). Thus the finite coefficient sums in the Lean definition are the usual Ehrhart variance.

The main declarations are `DouaiSharp.varianceExcess_gt_sylvester` (strict bound in any positive dimension), `DouaiSharp.sylvesterPoly_excess` and `DouaiSharp.sylvesterPoly_limit` (explicit family and limit), and `DouaiSharp.sharp_uniform_variance` (the infimum equals the constant and is not attained). Their axioms audits allow only Lean's standard mathematical axioms: propositional extensionality, classical choice, and quotient soundness. The Brunn–Minkowski proof uses the independently developed Lean isoperimetric-inequality formalization by Ho, adapted to the pinned Mathlib release under its original open-source license; no unverified analytic result is silently assumed.

The authors welcome independent checking of the mathematics, the model, and the source. Formal verification is not a claim of human peer review.
