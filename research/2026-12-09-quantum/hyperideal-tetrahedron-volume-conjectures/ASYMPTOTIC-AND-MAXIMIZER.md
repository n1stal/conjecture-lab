# Exact large-length asymptotic law for maximal volume of truncated tetrahedra

**Jaime Nistal · Conjecture Lab · AI-assisted research with OpenAI Codex**  
**Research preprint supplement · 9 December 2026.** Both the sharp asymptotic theorem and the eventual unique global maximizer theorem were independently reviewed by two internal AI reviewers, including the source scope, constants, compactness, attainment and uniformity. Not externally peer reviewed or Lean-verified; priority remains provisional. Companion to [the disproof](PROOF.md).


## Statement

This strengthens the already established disproof of Frigerio–Moraschini's Conjecture 3, in the same problem and paper, rather than introducing a separate problem. In the original curvature \(-1\) setting, let \(\mathcal T_\ell\) denote actual **compact fully truncated** hyperbolic tetrahedra whose six internal edge lengths (between truncation faces) are at least \(\ell>0\), and put
\[
M(\ell)=\sup_{\Delta\in\mathcal T_\ell}\operatorname{Vol}(\Delta).
\]
No existence of a compact maximizer is presumed. Write \(X=\cosh\ell\), and define
\[
b_*=\arccos(3/4),\qquad a_*=(\pi-b_*)/2,\qquad
V_\infty=V_{\mathrm{id}}+\frac34\int_{b_*}^{\pi/3}
\log\!\left(\frac{2(1-\cos b)}{2\cos b-1}\right)\,db,
\tag{1}
\]
where \(V_{\mathrm{id}}\) is the volume of the regular ideal tetrahedron. The integral is finite, strictly positive, and thus \(V_\infty>V_{\mathrm{id}}\). In fact
\[
\boxed{\quad M(\ell)=V_\infty+\frac{3\sqrt7}{8}
 \frac{\log(\cosh\ell)}{\cosh^2\ell}
+o\!\left(\frac{\log(\cosh\ell)}{\cosh^2\ell}\right).\quad}
\tag{2}
\]
Equivalently, the first correction is \((3\sqrt7/2)\ell e^{-2\ell}\). Moreover, every sequence of compact tetrahedra with shortest internal edge tending to infinity and volume asymptotically attaining this supremum has its labeled dihedral angle vector approach the four-point orbit of the vector with triangle angles \(a_*\) at edges among three vertices and common angle \(b_*\) at the three remaining edges to the distinguished fourth vertex. Thus the limiting optimal geometry has three ideal vertices, one genuinely hyperideal vertex, and the specified symmetry. This is an angle-limit classification, not a claim of existence or exact form of a finite-\(\ell\) maximizer.

## 1. Sources and exact scope

Frigerio–Moraschini, *On volumes of truncated tetrahedra with constrained edge lengths*, Periodica Mathematica Hungarica 79 (2019), 32–49, DOI 10.1007/s10998-018-00277-8, https://arxiv.org/pdf/1801.05326v3 . Their Conjecture 3 concerns exactly \(M(\ell)\) above and predicts the regular compact tetrahedron gives it for every positive \(\ell\); the small-\(\ell\) theorem remains valid. We use their §1.1 angle chart and Eqs. (1),(3),(4), §2 Eq. (6) Schläfli differential, and their Theorem 2.4 (Rivin [2008]) asserting continuous volume extension to the **compact closure of the dihedral-angle chart**. Strict angle concavity in the open chart is recalled in their Proposition 2.3 from Schlenker's work; it implies concavity on the closure by continuity.

Established related input, credited precisely: K. Feng, H. Ge and C. Liu, *Rigidity, volume and angle structures of 1-3 type hyperbolic polyhedral 3-manifolds*, arXiv:2501.08081v1 (14 Jan 2025), https://arxiv.org/pdf/2501.08081 , §2.3 p.10 Eq. (13) records the Lobachevsky volume formula for a partially truncated tetrahedron with one hyperideal and three ideal vertices, citing Leibon (2002) and Gu–Yau (2008). Its Lemma 2.3 records strict concavity in the three free angles, crediting Leibon, Schlenker and Rivin. The formula is
\[
2V=\Lambda\!\left(\frac{\pi-\sum_{i=1}^3 b_i}{2}\right)
  +\sum_{i<j}\Lambda(\theta_{ij}),\qquad
\Lambda(x)=-\int_0^x\log|2\sin u|\,du ,
\tag{3}
\]
where \(b_i=\theta_{i4}\), vertices \(1,2,3\) are ideal, and 4 hyperideal. This is the same boundary value as the compact truncated tetrahedron volume extension: Ushijima, *A volume formula for generalized hyperbolic tetrahedra*, arXiv:math/0309216, Theorem 1.1 (published 2006, DOI 10.1007/0-387-29555-0_13) provides a common volume formula for actual compact and partially ideal generalized tetrahedra, and Frigerio–Moraschini p.12 explicitly note that this formula is continuous on the closure of their chart. Thus the continuous extension evaluates to the ordinary finite volume of the nondegenerate 1-3 type tetrahedron at its positive-angle points. The angle conditions defining such 1-3 tetrahedra are also explicit in Feng–Ge–Liu §2.1. We do not claim (3) or its concavity as new, nor priority for optimizing that known formula alone. Below we independently derive the needed symmetric face derivative from the **compact** Schläfli formula, so even the value of the limit will not rest on extending a differential at an ideal vertex.

Targeted exact Frigerio–Moraschini/long-edge-volume and 1–3/prism literature through Dec 9, 2026 finds no previous proof of the constrained compact supremum asymptotic (2). The new claims are precisely the limit of the compact six-long-edge problem, rigidity of limiting angle vectors, and its sharp first correction. Priority is provisional. Related 2026 Chen–Yang quantum \(6j\) volume conjecture on one-edge manifolds and isoperimetric fixed-surface-area results are different problems.

## 2. Compactness and the limiting three-ideal faces

Use the original angle chart
\[
\mathcal O=\{\theta\in\mathbb R^6:\theta_{ij}>0,\quad
s_i:=\sum_{j\ne i}\theta_{ij}<\pi\ (i=1,2,3,4)\}.
\]
The closed polytope \(\overline{\mathcal O}\) is given by weak inequalities, is bounded and compact, and really is the closure (mix any point satisfying the weak inequalities with an interior regular point). Let \(V(\theta)\) be its continuous volume extension; it is concave and invariant under vertex permutations. For angles at each vertex \(i\) set \(d_i=2uvw+u^2+v^2+w^2-1\), with \(u,v,w\) the incident angle cosines. The elementary product identity is
\[
d_i=4\cos(s_i/2)\prod_{j\ne i}\cos(s_i/2-\theta_{ij}).
\tag{4}
\]
It follows by expanding cos addition/product identities, or by the Gram determinant factorization of the link triangle. For \(s_i<\pi\) and nonnegative incident angles, every cosine factor is strictly positive: \(|s_i/2-\theta_{ij}|\le s_i/2<\pi/2\). For \(s_i=\pi\) the first factor is zero. Hence on the entire closed chart
\[
d_i=0\quad\Longleftrightarrow\quad s_i=\pi.
\tag{5}
\]
The original length formula is
\[
\cosh L_{ij}=\frac{c_{ij}(\theta)}{\sqrt{d_i d_j}},
\tag{6}
\]
where each \(c_{ij}\) is their fixed trigonometric polynomial (Eq. (4) of their paper), bounded on the compact angle closure. In the open chart all ratios are positive and \(d_i>0\).

Suppose a sequence \(\theta^{(r)}\in\mathcal O\) has all \(L_{ij}\to+\infty\), and pass to a convergent subsequence of angle arrays \(\theta^{(r)}\to\theta^0\). Equation (6) forces \(d_i(\theta^{(r)})d_j(\theta^{(r)})\to0\) for every pair \(i\ne j\), since numerators are bounded. By continuity of \(d_i\) and (5), at most one vertex has \(s_i<\pi\) at the limit. Thus every limit lies in the union \(\mathcal F=\bigcup_{k=1}^4\mathcal F_k\) of the four closed convex faces
\[
\mathcal F_k=\{\theta\in\overline{\mathcal O}: s_i=\pi\text{ for all }i\ne k\}.
\tag{7}
\]
This conclusion is valid even when a limit has zero angles or degenerates, so it does not assume geometric nondegeneracy at the outset.

Relabel so that \(\theta\in\mathcal F_4\). Average over all permutations of vertices 1,2,3, keeping vertex4 fixed. The average stays in \(\mathcal F_4\) and by concavity/symmetry cannot decrease \(V\). The average has common triangle angle \(a\) and common fourth-incident angle \(b\), with \(2a+b=\pi\), \(3b\le\pi\) and \(0\le b\le\pi/3\). Thus the maximum volume on the entire union of faces is exactly the maximum along the compact one-dimensional curve
\[
a=(\pi-b)/2,\qquad 0\le b\le\pi/3.
\tag{8}
\]

## 3. Exact boundary derivative and maximum

Let \(V_0(b)\) denote the volume extension along (8). For \(0<b<\pi/3\) and small \(\varepsilon>0\), choose the actual compact tetrahedron with triangle edge angles \(a_\varepsilon=(\pi-b)/2-\varepsilon\) and fourth-incident angles \(b_\varepsilon=b-\varepsilon\). Its three triangle-vertex sums are \(\pi-3\varepsilon\), and the fourth is \(3b-3\varepsilon<\pi\). Thus it is in the open chart for every sufficiently small positive \(\varepsilon\), uniformly on any compact \(b\)-subinterval of \((0,\pi/3)\). Denote its volume by \(V_\varepsilon(b)\). Write \(A=\cos a_\varepsilon\), \(B=\cos b_\varepsilon\), and \(q=2A^2+B-1>0\). Substitution in the original length formula, as in the main counterexample proof, gives
\[
\cosh L_a=(A^2+B)/q,\qquad
\cosh L_b=A\sqrt{1+B}/\sqrt{q(2B-1)}.
\tag{9}
\]
Here \(L_a,L_b\) refer to the two length types at the indicated \(\varepsilon,b\). As \(\varepsilon\downarrow0\), on every such compact \(b\)-subinterval \(q\to0\) uniformly, \(A\to\sin(b/2)>0\), and \(B\to\cos b\in(1/2,1)\), all bounded away from problematic endpoints. Both cosh lengths and hence lengths tend uniformly to infinity. Since \(\operatorname{arcosh}y-\log(2y)\to0\) as \(y\to\infty\), uniformly in this limit,
\[
L_b-L_a/2
=\frac12\log\!\left(\frac{2 A^2(1+B)}{(2B-1)(A^2+B)}\right)+o(1)
\longrightarrow\frac12\log\!\left(\frac{2(1-\cos b)}{2\cos b-1}\right).
\tag{10}
\]
The last equality uses \(A^2=(1-B)/2\) at the limiting angles. The cancellation of divergent edge-length logarithms is exact before taking the limit.

By Schläfli on the actual compact chart, differentiating with respect to \(b\) gives
\[
V_\varepsilon'(b)=\frac34 L_a-\frac32 L_b.
\]
This has the uniform compact-subinterval limit
\[
V_0'(b)=-\frac34\log\!\left(\frac{2(1-\cos b)}{2\cos b-1}\right).
\tag{11}
\]
To justify differentiation of the limit, first integrate \(V_\varepsilon'\) between any two interior \(b\)-values, take \(\varepsilon\to0\) using uniform derivative convergence and continuous extension of volume, and then apply the fundamental theorem of calculus to the continuous limiting integrand. No derivative on the degenerating endpoints is assumed.

The argument of the logarithm is greater than 1 if \(b>b_*=\arccos(3/4)\) and less than 1 if \(b<b_*\). Indeed with \(B=\cos b\in(1/2,1)\), \(2(1-B)>2B-1\) exactly when \(B<3/4\). Thus \(V_0\) strictly increases on \((0,b_*)\) and strictly decreases on \((b_*,\pi/3)\). The unique maximum on the closed interval is attained at \(b_*\), by continuity at the endpoints. At \(b=\pi/3\), all angles equal \(\pi/3\), so \(V_0(\pi/3)=V_{\mathrm{id}}\), the regular ideal limit. Integrating (11) gives (1); the logarithmic singularity at \(\pi/3\) is integrable, since \(2\cos b-1\) vanishes linearly there with nonzero derivative. This proves \(\max_{\mathcal F}V=V_\infty\). The prior formula (3) gives the equivalent closed Lobachevsky expression
\[
V_\infty=\tfrac12\left[\Lambda\!\left(\frac{\pi-3b_*}{2}\right)
                  +3\Lambda(a_*)+3\Lambda(b_*)\right].
\tag{12}
\]
Indeed differentiating it via \(\Lambda'(x)=-\log(2\sin x)\) gives (11) using \(\cos(3b/2)=\cos(b/2)(2\cos b-1)\), and it agrees at \(\pi/3\). This is an independent check, not a newly claimed general volume formula.

The maximum on \(\mathcal F_4\) is unique. At the point \(\theta_*\) of (8) with \(b=b_*\), all six angles are positive, and \(s_4=3b_*<\pi\); hence it lies in the relative interior of this face. In a neighborhood of \(\theta_*\) within the face, the three independent angles are \(b_i=\theta_{i4}\), and the triangle angles are affine functions of them:
\[
\theta_{ij}=(\pi-b_i-b_j+b_k)/2,\qquad\{i,j,k\}=\{1,2,3\}.
\]
All seven arguments of \(\Lambda\) in (3) are strictly between 0 and \(\pi/2\) at \(\theta_*\), and remain so nearby. Since \(\Lambda''(x)=-\cot x<0\) there, the Hessian of (3) in the \(b_i\) is negative definite locally (the three independent \(b_i\) terms alone are negative definite, and the other affine terms are negative semidefinite). This also follows from the credited general Lemma 2.3. If a different point of \(\mathcal F_4\) had the same maximal volume, concavity on the closed face would make the entire joining line segment constant at that maximum. A nontrivial initial segment near \(\theta_*\) lies in its relative interior and contradicts this local strict concavity. Permuting the distinguished vertex gives the four unique maxima on the union \(\mathcal F\). In particular there is no additional all-four-ideal maximizer.

## 4. Exact supremum limit and rigidity of near maximizers

The function \(M\) is finite (bounded by the maximum of \(V\) on the compact closed angle chart), nonincreasing, and each admissible set nonempty because the regular tetrahedron exists for every \(\ell\). Its limit as \(\ell\to\infty\) therefore exists. For an arbitrary increasing unbounded sequence of lower bounds, take compact tetrahedra with volume within a vanishing positive error of those suprema. A subsequence of their angles converges. The compactness argument of Section 2 places its limit in \(\mathcal F\), and continuity gives \(\lim M(\ell)\le V_\infty\).

Conversely, take the symmetric compact family (9) at the fixed \(b=b_*\) and \(\varepsilon\downarrow0\). Both length types tend to infinity, and the volumes tend to \(V_\infty\) by continuity. In particular, for each fixed \(\ell\) there are arbitrarily close approximants to \(V_\infty\) satisfying all six lower bounds, so \(M(\ell)\ge V_\infty\). This proves the exact limit.

Further, for any sequence \(\ell_r\to\infty\) and admissible compact tetrahedra with volume within \(o(1)\) of \(M(\ell_r)\), every angle cluster point belongs to \(\mathcal F\) and has volume \(V_\infty\). Section 3's uniqueness then places every cluster point in the same four-point vertex-permutation orbit of \(\theta_*\). Compactness implies distance to that orbit tends to zero (otherwise an avoided-neighborhood subsequence has a different cluster point). Relabeling as needed, such a sequence tends to \(\theta_*\). This establishes the stability used below, with no assumption that a finite-\(\ell\) supremum is achieved.

## 5. Uniform normal-deficit volume expansion near the optimum

Work with any compact admissible angle vector \(\theta\) sufficiently near \(\theta_*\) with distinguished vertex4. For \(i=1,2,3\), put
\[
\delta_i=\pi-s_i>0,\qquad b_i=\theta_{i4}.
\]
Let \(\bar\theta\in\mathcal F_4\) be the ideal-face projection keeping the three \(b_i\) unchanged, and changing each triangle edge \(ij\) by
\[
\Delta_{ij}=(\delta_i+\delta_j-\delta_k)/2,\qquad \{i,j,k\}=\{1,2,3\}.
\tag{13}
\]
These increments sum to \(\delta_i\) at vertex \(i\). They can have either sign; they are individually of absolute value at most \((\delta_1+\delta_2+\delta_3)/2\). Since \(\theta_*\) has all angles strictly positive and \(s_4<\pi\), near enough to it the entire straight segment \(\theta(t)=\theta+t\Delta\), \(0\le t\le1\), has strictly positive angles, unchanged fourth sum, and the first three deficits \((1-t)\delta_i\). It lies in the actual compact chart for \(t<1\) and in the three-ideal face at \(t=1\). Choose a fixed neighborhood small enough that all these segments stay in a second fixed compact neighborhood of \(\theta_*\) in the closed chart.

The factorization (4) gives, uniformly on these segments for \(t<1\) and \(i=1,2,3\),
\[
d_i(\theta(t))=(1-t)\delta_i\,D_i(\theta(t)),
\quad
D_i(\phi)=4\frac{\sin((\pi-s_i(\phi))/2)}{\pi-s_i(\phi)}
 \prod_{j\ne i}\cos(s_i(\phi)/2-\phi_{ij}).
\tag{14}
\]
The quotient is continuously extended at zero using its limit \(1/2\). At \(\theta_*\) all product factors are positive. Thus \(D_i\) is bounded above and away from zero in the chosen neighborhood. The fourth \(d_4\) is also bounded away from zero there. All edge numerators \(c_{ij}\) are positive and bounded away from zero near \(\theta_*\), as follows either from the explicit formulas (9) at the limit or directly because all cosines of its acute edge angles are positive. Consequently (6) gives the uniform estimates
\[
L_{ij}(\phi)=-\tfrac12\log d_i(\phi)-\tfrac12\log d_j(\phi)+O(1)
\quad(i,j\le3)
\tag{15}
\]
for the compact segment points in the chart; here \(O(1)\) is independent of all \(\delta_i,t\). Indeed
\[
\operatorname{arcosh}y=\log y+\log(1+\sqrt{1-y^{-2}}),
\]
with the second logarithm between \(0\) and \(\log 2\) for every \(y\ge1\), and \(\log c_{ij}\) is uniformly bounded.

Only triangle angles change along the segment. The Schläfli derivative and the exact vertex sum of increments yield
\[
\begin{aligned}
\frac{d}{dt}V(\theta(t))
 &= -\tfrac12\sum_{1\le i<j\le3}\Delta_{ij} L_{ij}(\theta(t))\\
 &= \tfrac14\sum_{i=1}^3\delta_i\log d_i(\theta(t))
       +O(\delta_1+\delta_2+\delta_3).
\end{aligned}
\tag{16}
\]
In particular this estimate retains cancellation of log divergences even when individual deficits have vastly different orders of magnitude. Integrate first to any \(t<1\), and then let \(t\uparrow1\). Equation (14) and boundedness of \(\log D_i\) justify the integrable limit:
\[
\int_0^1\log d_i(\theta(t))\,dt
 =\log\delta_i-1+O(1)
\]
since \(\int_0^1\log(1-t)dt=-1\). Volume is continuous at \(t=1\). Therefore, with an error uniform for every sufficiently close compact angle vector (no comparability of deficits required),
\[
\boxed{\quad
V(\theta)-V(\bar\theta)
 =\frac14\sum_{i=1}^3\delta_i\log(1/\delta_i)
   +O(\delta_1+\delta_2+\delta_3).
\quad}
\tag{17}
\]

## 6. The exact leading constant in the constrained supremum

At \(\theta_*\), let \(B_*=\cos b_*=3/4\), \(A_*=\cos a_*=\sin(b_*/2)\), so \(A_*^2=1/8\), \(\sin b_*=\sqrt7/4\). Evaluating (14) at the ideal vertex limits gives
\[
D_i(\theta_*)=2\sin^2(a_*)\sin b_*=\frac{7\sqrt7}{16}\quad(i=1,2,3).
\]
The explicit angle polynomial (from (9), or directly original Eqs. (1),(4)) gives
\[
d_4(\theta_*)=(1+B_*)^2(2B_*-1)=\frac{49}{32},
\qquad
c_{i4}(\theta_*)=A_*(1+B_*)^2=\frac{49}{32\sqrt2}.
\]
Define the uniform limiting constraint coefficient
\[
C_*=\frac{c_{i4}(\theta_*)^2}{D_i(\theta_*)d_4(\theta_*)}
    =\frac{\sqrt7}{4}.
\tag{18}
\]
For a compact angle vector near \(\theta_*\) satisfying \(L_{i4}\ge\ell\), (6) and (14) at \(t=0\) imply
\[
\delta_i\le\frac{c_{i4}(\theta)^2}{X^2D_i(\theta)d_4(\theta)},
\qquad X=\cosh\ell.
\tag{19}
\]
In particular along any sequence of asymptotically maximizing compact vectors, relabeled to converge to \(\theta_*\), (19) gives \(\delta_i\le(C_*+o(1))X^{-2}\) simultaneously for the three vertices.

For the upper bound in (2), let \(\ell_r\to\infty\) be arbitrary, \(X_r=\cosh\ell_r\), and choose actual admissible compact angle vectors with volume within, for instance, \(X_r^{-3}\) of \(M(\ell_r)\). Their distance to the finite permutation orbit of \(\theta_*\) tends to zero by Section 4. Relabel each as needed, so all statements (17)–(19) hold. Since \(V(\bar\theta)\le V_\infty\), we have
\[
M(\ell_r)-V_\infty
 \le \tfrac14\sum_i\delta_i\log(1/\delta_i)
       + O(\sum_i\delta_i)+X_r^{-3}.
\]
For \(0<x<e^{-1}\), \(x\log(1/x)\) is increasing. Therefore (19) bounds each logarithmic term by
\[
(C_*+o(1))X_r^{-2}
\log\!\left(\frac{X_r^2}{C_*+o(1)}\right)
=(2C_*+o(1))X_r^{-2}\log X_r,
\]
uniformly over the three indices. The two error terms are \(o(X_r^{-2}\log X_r)\). Multiplying by \(X_r^2/\log X_r\) and taking a limsup yields an upper bound \(3C_*/2=3\sqrt7/8\).

For the matching lower bound, fix any \(0<\rho<1\) and for large \(\ell\) take the actual compact symmetric vector whose three fourth-incident angles are exactly \(b_*\), and whose three triangle angles are \(a_*-\delta/2\), with
\[
\delta=\rho C_* X^{-2}.
\tag{20}
\]
Its ideal-vertex deficits all equal \(\delta>0\), fourth sum \(3b_*<\pi\), and all angles are positive for large \(\ell\), so the original chart gives a genuine compact tetrahedron. In the limit \(d_i/\delta\to D_i(\theta_*)\), \(c_{i4}\to c_{i4}(\theta_*)\), \(d_4\to d_4(\theta_*)\), hence
\[
\frac{\cosh^2 L_{i4}}{X^2}
 =\frac{c_{i4}^2}{X^2\delta D_i d_4}
 \longrightarrow \frac1{\rho}>1.
\]
Every triangle edge has \(\cosh L_{ij}\) of order \(\delta^{-1}\) (positive finite limit numerator and \(d_i=d_j\) each of order \(\delta\)). Thus \(\cosh L_{ij}/X\to\infty\). All lengths are at least \(\ell\) for every sufficiently large \(\ell\), exactly the intended constraints; no partially ideal tetrahedron is used as a finite witness.

The ideal-face projection of this particular vector in (13) is exactly \(\theta_*\). Formula (17) therefore gives
\[
M(\ell)-V_\infty\ge
 \tfrac34\delta\log(1/\delta)-C\delta

\]
The normalized liminf \(X^2/\log X\) of the right side is \(3\rho C_*/2\). Since every fixed \(\rho<1\) works, let \(\rho\uparrow1\) to obtain the matching lower constant \(3C_*/2\). This proves (2), along all real lower bounds tending to infinity.

For comparison the regular compact tetrahedron with all lengths \(\ell\) tends to the regular ideal volume \(V_{\mathrm{id}}\); its angle is determined exactly by \(\cos\theta=X/(2X-1)\). Hence (1) identifies the exact positive limiting gap \(V_\infty-V_{\mathrm{id}}\), and (2) determines the first correction for the true unrestricted constrained supremum, not merely for the symmetric trial family.

This mathematical proof has no numerical optimization or unproved finite maximizer assumption. It strengthens the same Frigerio–Moraschini paper record, and does not count separately as another original conjecture.


## 7. First-order optimality forces the six limiting edge lengths

There is a useful stronger stability conclusion at the scale of the correction in (2). Suppose \(\ell_r\to\infty\) and actual compact admissible tetrahedra \(\theta^{(r)}\) have \(M(\ell_r)-V(\theta^{(r)})=o(X_r^{-2}\log X_r)\). Relabel their angles to converge to \(\theta_*\) as in Section 4, and put \(r_i=X_r^2\delta_i\) for \(i=1,2,3\) (the index \(r\) of the sequence is suppressed on \(r_i\)). By (19), \(0<r_i\le C_*+o(1)\). The elementary function \(x\log x\) is bounded on any bounded interval \(0<x\le C\), with continuous value zero at \(x=0\); thus (17) implies
\[
\frac{X_r^2}{\log X_r}\big(V(\theta^{(r)})-V_\infty\big)
=\frac12\sum_i r_i-\frac{X_r^2}{\log X_r}
 (V_\infty-V(\bar\theta^{(r)}))+o(1).
\]
The second displayed term is nonpositive. By (2) the left side tends to \(3C_*/2\). Since every \(r_i\le C_*+o(1)\), necessarily \(r_i\to C_*\) for each \(i\), and also the normalized ideal-face volume deficit tends to zero. Consequently the constraints to the distinguished vertex saturate:
\[
\frac{\cosh L_{i4}}{X_r}\longrightarrow1,\qquad
L_{i4}-\ell_r\longrightarrow0.
\]
For the three triangle edges, at \(\theta_*\) their numerator is
\[
c_{ij}=(1+B_*)(A_*^2+B_*)=\frac{49}{32};
\]
and \(X_r^2d_i\to D_i(\theta_*)C_*=\frac{49}{64}\) for each ideal vertex. Thus \(\cosh L_{ij}/X_r^2\to2\), or equivalently, since \(\operatorname{arcosh} y=\log(2y)+o(1)\),
\[
L_{ij}-2\ell_r\longrightarrow0\qquad (1\le i<j\le3).
\]
In particular all first-order maximizing families have, up to relabeling, the three edges incident to the genuinely hyperideal vertex equal to \(\ell+o(1)\) and the triangle edges equal to \(2\ell+o(1)\). This supplies a precise geometric description of the asymptotically optimal length profile, beyond the limiting angle classification. No finite-\(\ell\) exact optimizer is assumed.

## Eventual exact global maximizer for the six-long-edge hyperbolic tetrahedron problem

This is a further theorem strengthening the same Frigerio–Moraschini constrained-volume paper, following the sharp asymptotic law. It is not a new problem count. We use the volume extension, angle chart and Schläfli conventions of the earlier notes.

## Theorem

There is a finite \(\ell_1>0\) such that for every \(\ell\ge\ell_1\), the supremum \(M(\ell)\) of volumes of actual compact fully truncated tetrahedra with all six internal lengths at least \(\ell\) is **attained by a unique isometry class**. Its six dihedral angles, up to relabeling, consist of three equal triangle angles \(a_\ell\) among vertices \(1,2,3\), and three equal angles \(b_\ell\) at the edges to vertex \(4\). The three internal lengths to vertex \(4\) are **exactly** \(\ell\); each of the three triangle lengths is strictly larger than \(\ell\).

Consequently the true unrestricted maximization for every sufficiently large finite \(\ell\) reduces exactly to one variable (not an ansatz restricting competitors). With \(X=\cosh\ell\), set \(B=\cos b\), and
\[
a_X(b)=\arccos\sqrt{
\frac{X^2(2B-1)(1-B)}{2X^2(2B-1)-(1+B)}
}.
\tag{21}
\]
In a fixed sufficiently small interval about \(b_*=\arccos(3/4)\), valid for all sufficiently large \(X\), the unique critical maximizer \(b_\ell\) of the actual volume along \((a_X(b),a_X(b),a_X(b),b,b,b)\) gives the global maximizer; \(a_\ell=a_X(b_\ell)\). In particular \(b_\ell\to b_*\), \(a_\ell\to a_*=(\pi-b_*)/2\), and its other three lengths are \(2\ell+o(1)\), as in the first-order asymptotic law above.

We do not assert an explicit value of \(\ell_1\), determine the remaining finite transition regime, or disturb the authors' small-length regular-maximality theorem.

## 1. Prior facts and reduction to a uniform local coordinate patch

Use the original Frigerio–Moraschini open dihedral chart \(\mathcal O\), continuous volume extension to its compact closure, angle concavity, and length formula \(\cosh L_{ij}=c_{ij}/\sqrt{d_i d_j}\), as set out in the same-paper sharp asymptotic proof (Sections 1–7). Sources: arXiv:1801.05326v3, §1.1 Eqs. (1),(3),(4), §2 Eq. (6), Prop.2.3 and Thm.2.4 (credit Schlenker/Rivin). By the preceding sharp asymptotic theorem,
\[
\lim_{\ell\to\infty}M(\ell)=V_\infty
\]
and every near-maximizing sequence with shortest internal length tending to infinity has its angle array tending, up to relabeling, to \(\theta_*=(a_*,a_*,a_*,b_*,b_*,b_*)\). Its fourth vertex sum is \(3b_*<\pi\); first three sums equal \(\pi\). The other possible limits are its four marked relabelings. Their uniqueness on the limiting faces follows from the known partially ideal volume formula and local strict concavity (Feng–Ge–Liu arXiv:2501.08081, Eq.13 and Lemma2.3, credited to Leibon/Schlenker); the actual extended volume agrees at the positive-angle partially ideal points by the common generalized volume formula of Ushijima, as in the earlier proof.

For compact or boundary angles near \(\theta_*\), use coordinates
\[
b_i=\theta_{i4},\quad \delta_i=\pi-\sum_{j\ne i}\theta_{ij},
\qquad i=1,2,3,
\]
so the remaining angles are affine in these coordinates:
\[
\theta_{ij}=\frac{\pi-b_i-b_j+b_k-\delta_i-\delta_j+\delta_k}{2},
\quad \{i,j,k\}=\{1,2,3\}.
\tag{22}
\]
Write \(\mathbf b_*=(b_*,b_*,b_*)\). Choose a fixed sufficiently small closed Euclidean ball \(B_0\) about \(\mathbf b_*\) in \(\mathbb R^3\), invariant under permutations of its three coordinates. Choose \(\delta_0>0\) small enough that for \(\mathbf b\in B_0\) and \(0\le\delta_i\le\delta_0\) all six angles in (22) are strictly between \(0\) and \(\pi/2\), \(\sum_i b_i<\pi\), and the fourth vertex determinant \(d_4\) and all six \(c_{ij}\) stay strictly positive. All such vectors lie in the closed angle chart, and when every \(\delta_i>0\) they lie in the actual open chart. These conclusions follow by the strict inequalities at \((\mathbf b_*,0)\) and continuity on a sufficiently small patch, which also extends to an open neighborhood in the six coordinate variables. The \(b\)-ball may be reduced further as needed below.

Let \(V_0(\mathbf b)=V(\mathbf b,0)\), the smooth three-ideal face volume in this patch. Its unique face maximum occurs at \(\mathbf b_*\), and its Hessian is negative definite in a fixed neighborhood of that point. For an explicit check, the credited Lobachevsky formula
\[
2V_0=\Lambda((\pi-b_1-b_2-b_3)/2)+\sum_{i<j}\Lambda(\theta_{ij}(\mathbf b,0))
\]
has all seven arguments in \((0,\pi/2)\) near the optimum, with \(\Lambda''=-\cot<0\). The terms \(\Lambda(b_i)\) alone have negative definite diagonal Hessian; the other terms are negative semidefinite since their arguments are affine. By continuity and compactness, after taking \(B_0\) smaller the Hessian of \(V_0\) has eigenvalues uniformly bounded above by a strictly negative constant throughout \(B_0\). The \(V_0\) maximum at its center is strict, and there is a fixed positive volume gap on \(\partial B_0\).

We also fix an open marked angle neighborhood \(N_*\) of \(\theta_*\) contained in the above coordinate patch's interior in the \(b\)-variables and \(\delta_i<\delta_0\) on its intersection with the actual chart. Take the union \(N\) of its relabelings. For some \(c>0\) and all sufficiently large \(\ell\), **all** compact admissible angles outside \(N\) have volume at most \(V_\infty-c\). To prove this uniformly, the closed limiting three-ideal faces outside \(N\) form a compact set avoiding the four unique limiting maxima, so their continuous volumes have a strictly positive gap (or the set is empty). If the desired uniform gap failed, there would be a sequence of lower bounds tending to infinity with admissible angles outside \(N\) and volume tending arbitrarily close to \(V_\infty\); compactness gives a limiting angle point outside \(N\), in the limiting three-ideal faces by the already proved all-long-edge lemma, of volume \(V_\infty\), contradiction. Thus it suffices to optimize within this coordinate patch, since the chart contains admissible sequences with volume arbitrarily close to \(V_\infty\) for any fixed \(\ell\). We will also exhibit an actual point in the patch with volume above \(V_\infty-c\).

## 2. Analytic coordinates for the three active edge constraints

For each \(i=1,2,3\), the vertex determinant factors as
\[
d_i=\delta_i D_i(\mathbf b,\boldsymbol\delta),
\quad
D_i=4\frac{\sin(\delta_i/2)}{\delta_i}
\prod_{j\ne i}\cos\!\left(\frac{\pi-\delta_i}{2}-\theta_{ij}\right).
\tag{23}
\]
The quotient has its analytic value \(1/2\) at zero, so each \(D_i\) extends real analytically and positively throughout a sufficiently small open neighborhood of the patch (it is strictly positive at \(\theta_*\)). In particular \(D_i,d_4,c_{ij}\) are bounded above and away from zero uniformly there. Define
\[
H_i(\mathbf b,\boldsymbol\delta)
=\frac{c_{i4}(\theta)^2}{D_i(\theta)d_4(\theta)}>0.
\]
They are analytic, with bounded derivatives on a compact coordinate neighborhood. The constraint variables are
\[
t_i=\frac{1}{\cosh^2 L_{i4}}
=\frac{\delta_i}{H_i(\mathbf b,\boldsymbol\delta)}.
\tag{24}
\]
They extend to zero at the corresponding ideal faces. If \(\epsilon=X^{-2}\), the three length constraints to vertex 4 are exactly \(0<t_i\le\epsilon\) for compact points in the patch.

For every \(\mathbf b\in B_0\) and all \(\mathbf t\) with \(0\le t_i\le\epsilon\) (uniformly for sufficiently small \(\epsilon>0\)), there is a unique small solution
\[
\delta_i=t_i H_i(\mathbf b,\boldsymbol\delta)
\tag{25}
\]
in the fixed box \(0\le\delta_i\le\delta_0\). Indeed choose uniform positive bounds \(h_-\le H_i\le h_+\) and a uniform bound \(L_H\) for the operator norm of its \(\delta\)-gradient (using the sup norm) on the patch. For \(\epsilon h_+\le\delta_0\), the map \(\boldsymbol\delta\mapsto\mathbf t\odot\mathbf H(\mathbf b,\boldsymbol\delta)\) sends the closed box into itself. Its Lipschitz constant is at most \(\epsilon L_H<1/2\) for small \(\epsilon\), so the contraction mapping theorem gives a unique solution there. It satisfies
\[
h_- t_i\le\delta_i\le h_+t_i.
\tag{26}
\]
The implicit-function theorem gives a smooth, indeed analytic, solution \(\boldsymbol\delta(\mathbf b,\mathbf t)\) jointly in an open neighborhood of each such input, including \(\mathbf t=0\), since the derivative of the left-side implicit equation in \(\delta\) is \(I-\mathrm{diag}(\mathbf t)\,D_\delta H\), with uniformly bounded inverse. Local solutions coincide by uniqueness; all derivatives needed on the compact \(b\)-ball and sufficiently small \(t\)-cube are uniformly bounded. The zero boundary coordinates cause no log differentiation issue in (25) itself: if \(t_i=0\), exactly \(\delta_i=0\). For a compact vector every \(t_i>0\); such a vector in the patch satisfying the short-edge bounds comes from this unique solution.

In this entire small-\(\epsilon\) feasible patch the remaining three constraints are redundant. Indeed for positive \(t_i\le\epsilon\), (23),(26) give \(d_i\le C\epsilon\), and \(c_{ij}\ge c_0>0\). Thus the triangle-edge formula gives \(\cosh L_{ij}\ge c_1/\epsilon\) for \(i,j\le3\), which is strictly larger than \(X=\epsilon^{-1/2}\) for sufficiently small \(\epsilon\). Every \(b\) in the ball with all \(t_i\in(0,\epsilon]\) therefore gives a genuine compact tetrahedron satisfying all six length constraints, with the last three strictly above the bound. All adjustments in the following argument remain in that actual chart.

Differentiating (25) in \(t_j\) gives
\[
\frac{\partial\delta_i}{\partial t_j}
=\mathbf1_{i=j}H_i+t_i\sum_k
 \frac{\partial H_i}{\partial\delta_k}
 \frac{\partial\delta_k}{\partial t_j}.
\tag{27}
\]
The bounded inverse above implies a uniform bound on all first \(t\)-derivatives. Consequently, uniformly for small nonnegative \(t\),
\[
\frac{\partial\delta_j}{\partial t_j}=H_j+O(t_j)\ge h_-/2,\qquad
\frac{\partial\delta_i}{\partial t_j}=O(t_i)\quad(i\ne j).
\tag{28}
\]
These explicit off-diagonal factors will control arbitrarily disparate deficits near \(t_i=0\).

## 3. Exact smooth normal-coordinate residue of the volume

For compact coordinates in the patch, consider \(V(\mathbf b,\boldsymbol\delta)\) with \(\mathbf b\) fixed. Equation (22) and the actual Schläfli formula give
\[
\partial_{\delta_i}V=\tfrac14(L_{ij}+L_{ik}-L_{jk}),\qquad\{i,j,k\}=\{1,2,3\}.
\tag{29}
\]
Using (23) and the exact identity for \(\operatorname{arcosh}\), each triangle-edge length can be written
\[
L_{ij}=-\tfrac12\log\delta_i-\tfrac12\log\delta_j+R_{ij}(\mathbf b,\boldsymbol\delta),
\]
where the remainder is
\[
R_{ij}=\log c_{ij}-\tfrac12\log D_i-\tfrac12\log D_j
+\log\left(1+\sqrt{1-\delta_i\delta_jD_iD_j/c_{ij}^2}\right).
\tag{30}
\]
For a sufficiently small fixed coordinate patch, the square-root argument is strictly positive, the other log arguments positive, and all expressions extend analytically to an open neighborhood of \(\delta=0\), since the product term is zero there. They and their derivatives of every fixed finite order are uniformly bounded on a smaller compact patch. Equation (29) now cancels the other two log singularities exactly:
\[
\partial_{\delta_i}V=-\tfrac14\log\delta_i+R_i(\mathbf b,\boldsymbol\delta),
\qquad R_i=\tfrac14(R_{ij}+R_{ik}-R_{jk}).
\tag{31}
\]
The \(R_i\) are uniformly bounded analytic functions.

Integrate along the radial normal line \(s\boldsymbol\delta\), \(0<s\le1\), using volume continuity at \(s=0\) and the integrable \(\log s\) singularity. This proves the exact decomposition
\[
V(\mathbf b,\boldsymbol\delta)=V_0(\mathbf b)
  +\tfrac14\sum_i\delta_i(1-\log\delta_i)
  +W(\mathbf b,\boldsymbol\delta),\qquad
W=\int_0^1\sum_i\delta_i R_i(\mathbf b,s\boldsymbol\delta)\,ds.
\tag{32}
\]
The convention \(\delta_i\log\delta_i=0\) at zero gives its continuous extension to every face of the nonnegative box, by density of the compact points. The function \(W\) itself extends smoothly across \(\delta=0\) and all coordinate-zero faces, since its integrand is smooth with all required derivatives uniformly bounded on a compact parameter interval, even for sufficiently small signed \(\delta\). It satisfies \(W(\mathbf b,0)=0\) identically. In particular its fixed finite-order derivatives remain bounded, and any derivative only in \(b\) is \(O(\max_i|\delta_i|)\) uniformly by the mean-value theorem and its vanishing at zero. This supplies the derivative estimates without making a differentiability assertion for the singular summands at the ideal boundary.

## 4. All three short-edge constraints saturate exactly

Fix \(\mathbf b\in B_0\), and let \(0<t_i\le\epsilon\). The volume along these actual compact feasible points is differentiable in \(\mathbf t\). Equations (28),(31) give
\[
\partial_{t_j}V(\mathbf b,\boldsymbol\delta(\mathbf b,\mathbf t))
=\sum_i(-\tfrac14\log\delta_i+R_i)\,\partial_{t_j}\delta_i.
\]
For the diagonal term \(i=j\), (26) gives \(\delta_j\le h_+\epsilon\); the factor \(-\tfrac14\log\delta_j+R_j\) is therefore at least \(\tfrac14\log(1/\epsilon)-C\), and the derivative is at least \(h_-/2>0\). For each off-diagonal term, (26),(28) and boundedness of \(R_i\) give the uniform absolute bound
\[
C t_i(1+|\log\delta_i|)
\le C' t_i(1+|\log t_i|)
\le C''\epsilon(1+\log(1/\epsilon)).
\]
The last inequality follows from monotonicity of \(x(1-\log x)\) for \(0<x\le1\), and the constants are independent of all ratios \(t_i/t_j\), even when one tends to zero much faster than the others. Thus every \(\partial_{t_j}V\) is strictly positive throughout the positive \(t\)-cube once \(\epsilon\) is sufficiently small, uniformly in \(\mathbf b\).

Holding \(\mathbf b\) and the other two positive coordinates fixed, increasing \(t_j\) to \(\epsilon\) increases the actual compact feasible volume strictly unless it was already \(\epsilon\). Do this successively for each coordinate; feasibility of all six edges holds throughout by Section 2. Therefore among compact feasible vectors in the patch, for every fixed \(\mathbf b\), the unique maximum occurs at
\[
\mathbf t=(\epsilon,\epsilon,\epsilon),
\tag{33}
\]
that is, \(L_{i4}=\ell\) exactly for all three \(i\). Formula (32) also extends the inequality to possible zero-coordinate boundary vectors by continuity, but no such boundary vector is needed as a maximizer or witness. In particular possible divergence of \(\partial_{t_i} V\) at zero creates no gap in monotonicity on the actual open chart.

## 5. The reduced finite-volume function is strictly concave in the remaining coordinates

Set \(\mathbf t=\epsilon\mathbf1\) as in (33), and let
\[
F_\epsilon(\mathbf b)=V(\mathbf b,\boldsymbol\delta(\mathbf b,\epsilon\mathbf1))
\quad(\mathbf b\in B_0).
\]
These are volumes of actual compact feasible tetrahedra, not boundary values. We prove \(F_\epsilon\to V_0\) in \(C^2(B_0)\).

By the smooth solution of (25), write
\[
\delta_i(\mathbf b,\epsilon\mathbf1)=\epsilon\, h_i(\mathbf b,\epsilon),
\quad
h_i(\mathbf b,\epsilon)=H_i(\mathbf b,\boldsymbol\delta(\mathbf b,\epsilon\mathbf1)).
\]
These \(h_i\) and their first two \(b\)-derivatives are uniformly bounded, with \(h_i\ge h_->0\), by smoothness and the compact patch. Their logs have the same uniform derivative bounds. The explicit singular part of (32) therefore has \(C^2\) norm
\[
\left\|\delta_i(1-\log\delta_i)\right\|_{C^2(B_0)}
=\left\|\epsilon h_i(1-\log\epsilon-\log h_i)\right\|_{C^2(B_0)}
=O(\epsilon(1+\log(1/\epsilon))).
\tag{34}
\]
The \(W\)-term composed with this solution has \(C^2\) norm \(O(\epsilon)\): \(\delta_i\) and its first two \(b\)-derivatives are \(O(\epsilon)\), \(W\) and its pure \(b\)-derivatives vanish at \(\delta=0\) and thus are \(O(\epsilon)\) on the composed patch, and all other derivatives of \(W\) are uniformly bounded, so the ordinary chain rule gives the stated bound. Combining with (32) proves the claimed \(C^2\)-convergence with explicit order \(O(\epsilon(1+\log(1/\epsilon)))\).

The Hessian of \(V_0\) on the fixed ball has all eigenvalues uniformly strictly negative by Section 1. Thus the Hessian of \(F_\epsilon\) is also negative definite on the ball for all sufficiently small \(\epsilon>0\), so \(F_\epsilon\) is strictly concave on this convex ball. It is continuous on the compact closed ball and attains a unique maximum there. The maximum is interior for small \(\epsilon\): \(V_0\) has a positive fixed gap between its center maximum and its boundary values, and \(F_\epsilon\to V_0\) uniformly. Let \(\mathbf b_\epsilon\) be this unique interior maximizer. Necessarily \(\mathbf b_\epsilon\to\mathbf b_*\) by the same compactness and gap argument (or by uniform convergence and uniqueness).

All the constraints, their unique inverse solution and the volume are invariant under permuting vertices \(1,2,3\) while fixing 4. The ball is invariant under the same group. Hence \(F_\epsilon\) is symmetric in its three arguments, and its unique maximizer has \(b_1=b_2=b_3=b_\ell\). The unique solution of (25) at the symmetric \(\mathbf b_\epsilon\) and equal \(t_i\) is invariant as well, so \(\delta_1=\delta_2=\delta_3\); by (22) all triangle angles are equal to \(a_\ell\). This is an actual marked compact maximizer in the patch, with its three short-edge lengths exactly \(\ell\) and remaining lengths strictly larger, not a limit at infinity. Substitution of the two symmetric length formulas into \(L_b=\ell\) gives (21): solve
\[
X^2(2B-1)(2A^2+B-1)=A^2(1+B)
\]
for \(A^2=\cos^2 a\). The denominator in (21) is positive for all sufficiently large \(X\) uniformly near \(b_*\), as \(2B-1>0\) there. The chosen positive square root and arccos give the unique acute triangle angle in the patch. The reduced volume along this curve is strictly concave in \(b\) on its intersection with the ball, since it is \(F_\epsilon(b,b,b)\). Its critical point is unique, interior to a sufficiently small fixed interval.

Finally this is the global maximum on the original \(\mathcal T_\ell\) for every sufficiently large \(\ell\). Any admissible compact vector outside the orbit of \(N_*\) has volume at most \(V_\infty-c\) by Section 1, while the constructed maximum has volume tending to \(V_\infty\) (already \(F_\epsilon(\mathbf b_*)\to V_\infty\)). Every admissible compact vector inside the orbit of \(N_*\), after relabeling, lies in the local \(b\)-ball and \(t\)-cube, hence has volume at most \(F_\epsilon(\mathbf b)\le F_\epsilon(\mathbf b_\epsilon)\) by Sections 4–5. Equality forces all \(t_i=\epsilon\) and the unique \(b\)-maximizer. The angle chart identifies exactly one marked tetrahedron up to marking-preserving isometry. The relabeled marked versions are the same unmarked tetrahedron. This proves attainment, uniqueness, exact symmetry, and exact active constraints globally for all sufficiently large finite \(\ell\).

## 6. Optional asymptotic angular shift

The reduced description also gives the leading shift of the exact maximizing angle \(b_\ell\). Let \(C(b)\) be the limiting \(\delta/\epsilon\) coefficient on the symmetric ideal face with \(2a+b=\pi\). From the length formulas and \(d_i\sim (1+\cos b)\sin b\,\delta_i\),
\[
C(b)=\frac{\sin b}{2(2\cos b-1)},\quad C(b_*)=\frac{\sqrt7}{4},
\quad C'(b_*)=\frac52.
\]
The smooth inverse implies \(\delta(b,\epsilon)=\epsilon C(b)+O(\epsilon^2)\) in \(C^2\) on the fixed interval. Restrict (32) to equal \(b_i=b\) and equal \(\delta_i=\delta(b,\epsilon)\), then differentiate once in \(b\). The smooth residue contributes \(O(\epsilon)\), and the singular terms give uniformly
\[
\frac{d}{db}F_\epsilon(b,b,b)
=V_0'(b)+\frac34\epsilon C'(b)\log(1/\epsilon)+O(\epsilon).
\]
Here \(V_0(b)\) now denotes the volume along the symmetric ideal curve, as in the sharp asymptotic theorem. Its exact derivative there yields \(V_0''(b_*)=-3\sqrt7/2\), by differentiating the logarithm in (11). At the unique interior critical point \(b=b_\ell\), use \(b_\ell\to b_*\) and the negative second derivative to obtain first \(|b_\ell-b_*|=O(\epsilon\log(1/\epsilon))\) by the mean-value theorem, then divide the critical equation by \(\epsilon\log(1/\epsilon)\). This gives
\[
\lim_{\ell\to\infty}\frac{b_\ell-b_*}{\epsilon\log(1/\epsilon)}
=\frac{5}{4\sqrt7},
\qquad
b_\ell=b_*+\frac{5}{2\sqrt7}\frac{\log X}{X^2}
+o(\log X/X^2).
\]
The first-order volume coefficient and edge asymptotics remain those of the preceding theorem.

Priority caveat: this theorem uses standard analyticity/implicit-function/strict-concavity machinery, as well as the explicitly credited original hyperbolic angle facts. The new result is the actual global finite-large-\(\ell\) compact maximizing tetrahedron characterization for Frigerio–Moraschini's prescribed six length lower bounds. No new original conjecture count, numerical optimization, formal Lean proof, or external endorsement is asserted.
