# Sharp leading constant for regular graphs of large odd girth

Source: Chen Wang, *Asymptotic Spectral Bounds under Odd-Girth Constraints*,
[arXiv:2610.05172v1](https://arxiv.org/abs/2610.05172v1), conclusion p.45. Wang proves order \(g^{-3}\),
with upper constant 12, and conjectures
\[
 \lim_{g\to\infty,\ g\ {\rm odd}} g^3\gamma_g^{\rm reg}=\pi^2.
\]
Here \(\gamma_g^{\rm reg}\) is the supremum of
\((d+\lambda_{\min}(G))/|V(G)|\) over finite \(d\)-regular graphs with
odd girth at least g. This proof resolves precisely that conjecture,
not the corresponding problem for irregular or weighted graphs.

The complete formal theorem `WangRegular.wang_regular_sharp_limit` is proved in Lean 4.36.0, using only `propext`, `Classical.choice`, and `Quot.sound`. The mathematical argument below is accompanied by the exact source model and all proof modules.

## Cone vectors and the Fourier combination

Let G be a finite nonbipartite \(d\)-regular graph on n vertices,
with shortest odd cycle of length \(h=2m+1\ge g\). Disconnected
components cause no difficulty; use cones zero outside the component
containing the cycle. Index the vertices of a shortest odd cycle
\(C=(c_0,\ldots,c_{h-1})\) cyclically.

A shortest odd cycle is isometric. Indeed for any two cycle vertices
the shorter cycle arc has length \(j\le m\). If a shorter walk of
length \(\ell<j\) joins them, then one of the two closed walks
using that walk and one cycle arc is odd. The one using the shorter
arc has length \(\ell+j<h\); the one using the longer arc has length
\(\ell+h-j<h\). Any odd closed walk contains an odd cycle no longer
than itself (split at repeated vertices, retaining an odd part), so
either is a contradiction.

For each cycle vertex \(c_u\) use Wang's cone vector
\[
 q_u(v)=
 \begin{cases}
 (-1)^{\operatorname{dist}(c_u,v)}(m-\operatorname{dist}(c_u,v)),
  &\operatorname{dist}(c_u,v)<m,\\
 0,&\text{otherwise}.
 \end{cases}
\]
For every edge xy, \(|q_u(x)+q_u(y)|\le1\).
If both endpoints are at distance less than m, their distances differ
by at most one; equal distances would give an odd closed walk of
length at most \(2m-1<h\) through the edge. Thus they differ by exactly
one, giving opposite signs and magnitudes differing by one.
At a boundary edge only a cone value of magnitude 1 can remain;
otherwise both values are zero. This is precisely Wang's pointwise
cone bound, credited to his Theorem 5.1.

Take
\[
 \zeta=\exp\!\left(i\pi(1-1/h)\right),\quad
 F(v)=\sum_{u=0}^{h-1}\zeta^u q_u(v).
\]
Since h is odd, \(\zeta=\exp(2\pi i m/h)\) is a primitive h-th root
of unity, so its powers enumerate the equally spaced grid.

For every edge xy the real numbers \(b_u=q_u(x)+q_u(y)\) lie in [-1,1].
For any complex number its norm is the maximum of its rotated real
parts. Consequently
\[
 |F(x)+F(y)|
 \le B_h:=\sup_{\theta\in\mathbb R}
 \sum_{j=0}^{h-1}|\cos(2\pi j/h+\theta)|
 \le \frac{2h}{\pi}+2\pi .
\]
The final inequality follows by uniform Riemann sums: \(|\cos|\) is
1-Lipschitz and each mesh interval has length \(2\pi/h\), so the error
in the averaged values is at most \(2\pi/h\); the integral over
any full period is 4. For the remainder write
\(B=2h/\pi+2\pi\).

By isometry, on the cycle the cone profile is determined by cyclic
distance, so the Fourier convolution is exactly
\[
 F(c_v)=\zeta^v A_h,\qquad
 A_h=\sum_{j=-(m-1)}^{m-1}(m-|j|)\exp(-i\pi j/h).
\]
The sign \((-1)^{|j|}=(-1)^j\) cancels the fast factor
\(\exp(i\pi j)\) in \(\zeta^j\). This Fejér triangular sum is real
and positive:
\[
 A_h=\left|\sum_{j=0}^{m-1}\exp(-i\pi j/h)\right|^2
 =\frac{\sin^2(m\pi/(2h))}{\sin^2(\pi/(2h))}
 \sim\frac{2 h^2}{\pi^2}.
\]
(The first equality counts ordered pairs with difference j.) The formalization also derives this exact formula by a finite second-difference identity. Writing \(p_i=(-1)^{\operatorname{dist}_C(0,i)}(m-\operatorname{dist}_C(0,i))_+\), the cyclic expression
\[
  2p_i+p_{i+1}+p_{i-1}
 =2\mathbf1_{i=0}+(-1)^{m-1}(\mathbf1_{i=m}+\mathbf1_{i=m+1}).
\]
Multiplication by \(\zeta^i\), followed by summation and cyclic shifts, multiplies the left-hand transform by \(2+\zeta+\zeta^{-1}=4\sin^2(\pi/(2h))\). The right side simplifies to \(4\sin^2(m\pi/(2h))\). Their quotient gives the same \(A_h\) exactly. Translation supplies the factor \(\zeta^v\) at root \(v\).

If v is adjacent to a cycle vertex, the reverse triangle inequality
on the edge gives
\[
 |F(v)|\ge A_h-B.
\]
This holds for cycle vertices too, as they each have cycle neighbors.

Every vertex of G has at most two neighbors in C when h≥5.
For two distinct cycle neighbors x,y, their paths via the vertex
have length 2. The odd cycle arc between x,y must have length
at least \(h-2\); hence the other, even arc has length exactly 2.
Thus any two neighbors on C have cyclic distance 2. A set of
three mutually distance-2 vertices of an odd cycle of length at
least 5 is impossible (the two vertices distance 2 from a fixed
one differ by 4, whose cyclic distance is not 2 for odd h≥5).
This argument also covers a cycle vertex itself, by isometry.
Double counting gives
\[
 |N(C)|\ge hd/2.
\]

## Rayleigh quotient and limit

For sufficiently large h, \(A_h>B\). Regularity supplies the
exact complex signless Laplacian energy identity
\[
 d\|F\|^2+\langle F,AF\rangle
 =\sum_{xy\in E(G)}|F(x)+F(y)|^2.
\]
The Hermitian Rayleigh inequality (or apply the real Rayleigh inequality
separately to real and imaginary parts) gives
\[
 (d+\lambda_{\min})\|F\|^2\le nd B^2/2,\qquad
 \|F\|^2\ge hd(A_h-B)^2/2.
\]
Therefore
\[
 \frac{d+\lambda_{\min}}n
 \le \frac{B^2}{h(A_h-B)^2}
 =\frac{\pi^2+o(1)}{h^3}.
\]
Here the error depends solely on h, uniformly over all finite graphs.
Bipartite graphs have \(d+\lambda_{\min}=0\), by the parity
eigenvector; the zero-degree case is trivial. Taking the supremum
over all h≥g gives limsup at most \(\pi^2\), because for every
\(\varepsilon>0\), for all sufficiently large h the right side is
at most \((\pi^2+\varepsilon)/h^3\le(\pi^2+\varepsilon)/g^3\).

For the lower bound take the odd cycle \(C_g\), which is 2-regular
on g vertices with odd girth g. Its least eigenvalue is
\(-2\cos(\pi/g)\). For the lower bound alone it suffices that no eigenvalue is smaller. This follows from the familiar cycle spectrum. The formal proof establishes it directly: an eigenvector $f$ satisfies $Sf+S^{-1}f=tf$, with $S$ the cyclic shift. Choose a nonzero root $r$ of $X^2-tX+1$. Either $Sf=rf$, or the nonzero vector $Sf-rf$ is an $r^{-1}$-eigenvector of $S$. By $S^g=1$, $r^g=1$, so $t=r+r^{-1}=2\cos(2\pi j/g)$, which is at least $-2\cos(\pi/g)$ for odd $g$. Thus
\[
 g^3\gamma_g^{\rm reg}\ge g^2(2-2\cos(\pi/g))\to\pi^2.
\]
Combining the two proves the conjectured sharp constant.

The key innovation is using a complex linear combination of Wang's
cone vectors with a high-frequency root of unity, rather than averaging
individual Rayleigh quotients. The uniform projection bound for
real edgewise errors yields the exact asymptotic constant.


## Formal scope and reproducibility

The standalone Challenge uses Mathlib finite simple graphs on `Fin n` with (n>0), their actual real adjacency matrix and Hermitian eigenvalues. The smallest adjacency eigenvalue is the infimum over the finite spectrum. Odd girth at least (g) is stated exactly as the absence of odd cycles of length below (g), using Mathlib closed walks satisfying `Walk.IsCycle`. The source supremum is `sSup regularValues`, with no connectedness, degree or bipartiteness restriction beyond regularity; nonemptiness and boundedness are proved.

Every finite simple graph on a nonempty finite vertex set can be relabelled by `Fin n` without changing its regularity, cycle lengths, order or spectrum. The odd-index parametrization (g=2m+1) is exactly the stated limit along positive odd integers.

Principal modules:

- `WangModel`: source supremum, actual finite adjacency eigenvalues and bounds.
- `OddWalk`, `CycleGeometry`, `CycleNeighbors`, `WangCone`: shortest odd-cycle extraction, cycle isometry, at most two cycle incidences per vertex, regular incidence count and signed distance-cone edge bound.
- `WangRayleigh`, `WangUpper`, `WangBipartite`: Hermitian positive semidefinite shift, complex signless directed-edge energy, normalized finite graph estimate, and no-odd-walk case.
- `WangGridIntegral`, `WangPhaseBound`: exact translated grid bound by absolute-cosine integration, phase permutation and real projection.
- `WangPhaseShift`, `WangProfileCurvature`, `WangFourierCurvature`, `WangFourierEval`: exact triangular Fourier coefficient.
- `WangCycleArith`, `WangCycleModes`, `WangCycleLower`, `WangCycleLimit`: actual odd-cycle lower bound and its limit.
- `WangUpperLimit`, `WangLimitJoin`, `Solution`: exact trigonometric limit, supremum over all graphs with possibly greater odd girth, and unconditional selected theorem.

The finite graph inequality is not a computed graph search or a finite table. There are no conjectural premises in the final theorem. Ordinary Lean axioms are the only dependencies beyond Mathlib's established mathematics. The proof does not settle the distinct irregular-graph sharp constant or unrelated abstract moment problems.

### Attribution and prior work

The odd-girth spectral problem and signed cone vectors are due to Chen Wang. The order (g^{-3}), the earlier upper constant 12, and the odd-cycle lower construction are already in the source. The new part is the simultaneous complex Fourier combination of all cycle-rooted cones, with a uniform projection estimate for their real edge errors and a double count of the resulting large values on cycle neighbors. We do not claim priority for the familiar spectral theorem, Fourier identities, Riemann sum estimate, or shortest-cycle geometry.

The result was developed with OpenAI-assisted mathematical research and formalization. The source paper's author has not endorsed this proof; mechanical verification is not human peer review.
