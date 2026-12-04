# Sharp full-sequential discrimination prefactor for negative equi-overlap pure states

Private mathematical addendum, 2026-12-04 UTC. This supersedes only the full-sequential bounds (4) and corresponding nonclaim in §7 of the pinned companion PROOF.md (SHA256 1c1959daeaab7d86a4a2fd3accfbe200de569de57d6c7e6516af636aa0572685). Its other statements, notably the separate one-copy price of order \(d/H_d\), are unchanged. The original Vienna/OQP31 ratio-one question was already disproved for trine states by Yuxuan Zhang, 5 November 2026, *The error prefactor for sequential discrimination of trine states*, Theorem 1 (https://yuxuanzhang1995.github.io/assets/pdf/agentic/trine-error-prefactor-v1.1.pdf). This addendum is instead an exact theorem for an entire continuous family in every finite cardinality. It is mathematical, not yet a kernel-checked result.

## Theorem

Let \(m\ge2\) and \(0<r<1\), where \(r\le1/(m-1)\). Let \(\psi_1,\ldots,\psi_m\) be actual normalized pure state vectors in a finite-dimensional complex Hilbert space, satisfying
\[
\Gamma_{ij}=\langle\psi_i,\psi_j\rangle=
\begin{cases}1&i=j,\\-r&i\ne j.\end{cases}
\]
Use uniform prior \(p_i=1/m\). Define \(E_N\) as the optimal minimum-error probability under arbitrary collective POVMs on the \(N\) copies, and \(L_N\) as the infimum over all adaptive individual-copy POVMs with arbitrary classical feedback and no retained quantum memory, including horizon-dependent strategies. Then
\[
\boxed{\displaystyle \lim_{N\to\infty}\frac{L_N}{r^{2N}}=\frac{(m-1)^2}{4},\qquad
\lim_{N\to\infty}\frac{E_N}{r^{2N}}=\frac{m-1}{4},\qquad
\lim_{N\to\infty}\frac{L_N}{E_N}=m-1.}
\]
The Gram matrix is \((1+r)I-r\mathbf1\mathbf1^T\), positive semidefinite by the parameter range. Its invariant cyclic relabeling is implemented by a unitary on the physical span (identical Grams, preserving any linear relations), so these are genuine geometrically uniform ensembles. They require dimension \(m\) when \(r<1/(m-1)\), and dimension \(m-1\) at equality. The regular \(d\)-simplex family \(m=d+1,r=1/d\) therefore has **exact full-sequential limiting error ratio \(d\)**, not merely an unbounded lower bound. The case \(m=2\) is the known binary equality; the case \(m=3,r=1/2\) is Zhang's trine.

## 1. Negative-phase prior potential

Use the same prior-weight convention as PROOF.md. For any nonnegative prior vector \(p\) (not necessarily normalized), write
\[
M=\sum_i p_i,\quad
a=\max_i\sqrt{p_i},\quad
w\in\arg\max_i p_i,\quad
b=\sum_{i\ne w}\sqrt{p_i},\quad
S=\sum_{i<j}\sqrt{p_i p_j}.
\]
Set
\[
\ell(p)=(a-b)_+,\qquad R(p)=M-\ell(p)^2,\qquad
T(p)=\frac{R(p)^2}{4M},
\]
where \(T=0\) if \(M=0\). These functions depend only on \(p\), not on the choice of the tied maximizer. Since \(\ell\le a\le\sqrt M\), \(0\le R\). Also
\[
0\le R\le2ab\le2S. \tag{A1}
\]
Indeed, if \(a\ge b\), then
\[
R=2ab-2\sum_{i<j;\ i,j\ne w}\sqrt{p_i p_j}\le2ab.
\]
If \(a<b\), then \(R=M\le a^2+ab\le2ab\), because each minority \(\sqrt{p_i}\le a\). Both cases include one-label or zero priors by continuity.

Let an arbitrary actual first-copy POVM \((E_y)\) have updated unnormalized weights \(p_i(y)=p_i\langle\psi_i,E_y\psi_i\rangle\). For an effect \(E_y\), the reverse triangle inequality applied to the vectors \(\sqrt{p_i}E_y^{1/2}\psi_i\) gives
\[
\ell(p(y))\le\left\|\sum_i\sqrt{p_i}E_y^{1/2}\psi_i\right\|.
\]
This uses the posterior-maximizing index, not necessarily the original \(w\). Sum squared inequalities and use completeness:
\[
\sum_y\ell(p(y))^2\le
\left\|\sum_i\sqrt{p_i}\psi_i\right\|^2=M-2rS.
\]
In the continuous-outcome case use the positive operator density with respect to the POVM trace measure as in the companion §3; integrate the same square inequality, so no finite-outcome restriction is used. Consequently
\[
\sum_y R(p(y))\ge2rS\ge rR(p). \tag{A2}
\]
Since \(\sum_y M(p(y))=M\), weighted Cauchy--Schwarz implies
\[
\sum_y T(p(y))\ge\frac{(\sum_y R(p(y)))^2}{4M}\ge r^2 T(p). \tag{A3}
\]
In particular the first inequality in (A2) yields the stronger one-step lower bound \(\sum_yT(p(y))\ge r^2 S^2/M\) whenever \(M>0\).

For the uniform prior \(M=1\) and \(S=(m-1)/2\), so the first measurement has aggregate \(T\) at least \(r^2(m-1)^2/4\). Applying (A3) conditionally to all later actual local measurements, along **every** \(N\)-copy adaptive policy (including horizon-specific choices) gives
\[
T_N:=\sum_{\text{histories }y}T(p(y))
\ \ge\ r^{2N}\frac{(m-1)^2}{4}. \tag{A4}
\]
All history sums over general classical outcomes stand for their integrals. No postselection or assumption of identical measurement choices is involved.

## 2. From the potential to the exact achievable asymptotic prefactor

Recall the complete-pair costs from the pinned companion:
\[
C(p)=\sum_{i<j}\frac{p_i p_j}{p_i+p_j},\qquad
G(p)=\sum_{i<j}G_{ij}(p),\qquad
G_{ij}(p)=\frac{(p_i p_j)^2}{(p_i+p_j)^3},
\]
with zero-denominator terms zero. Put \(V_0(p)=\sum_{i\ne w}p_i\), the actual MAP error without another copy. The companion §§5--6 established
\[
F_\infty:=\sup_k r^{-2k}\inf_{\text{all }k\text{ local steps}} C_k
=\lim_{N\to\infty} L_N/r^{2N}. \tag{A5}
\]
Here aggregate costs \(C_k,G_k\) are sums of the corresponding prior potentials over all classical histories. If \(F_\infty<\infty\), for horizon-\(N\) policies chosen so \(C_N/r^{2N}\le F_N+1/N\), the companion (19) proved \(G_N/r^{2N}\to0\). It also proved \(V_0\le C+4G\) in (20), and directly \(V_0\le2C\) since each pair \(wi\) contributes at least \(p_i/2\).

We now compare the new potential to these exact costs. By (A1),
\[
T(p)\le a^2 b^2/M\le b^2
=V_0(p)+2\sum_{i<j;\ i,j\ne w}\sqrt{p_i p_j}.
\]
For each minority pair, with the zero case interpreted continuously,
\[
\sqrt{p_i p_j}
= \bigl(G_{ij}(p)(p_i+p_j)^3\bigr)^{1/4}
\le G(p)^{1/4}(2C(p))^{3/4}.
\]
Here \(p_i+p_j\le V_0\le2C\), since both are minority labels. It follows that
\[
T(p)\le C(p)+4G(p)+2^{7/4}\binom{m-1}{2} C(p)^{3/4}G(p)^{1/4}. \tag{A6}
\]
Hölder's inequality after aggregation over terminal histories gives the same inequality replacing \(T,C,G\) by \(T_N,C_N,G_N\). All terms are homogeneous of degree one in the prior weights. In the finite \(F_\infty\) case divide by \(r^{2N}\) along the near-minimizing sequence just specified. The fourth-potential term tends to zero and the mixed term tends to zero since the normalized \(C_N\) is bounded. Equations (A4)--(A6) imply
\[
F_\infty\ge(m-1)^2/4.
\]
If \(F_\infty=\infty\), the lower inequality holds already by (A5). The next explicit physical strategy establishes finiteness and equality, hence this distinction creates no additional hypothesis.

## 3. Matching actual local measurement strategy

Choose \(x,y>0\) real with \(x^2+y^2=1/(m-1)\), \(2xy=r\). For example their squared values are
\[
\frac12\left(\frac1{m-1}\pm\sqrt{\frac1{(m-1)^2}-r^2}\right).
\]
The parameter range guarantees these exist. For each unordered pair of distinct labels \(i,j\), make two amplitude rows, with entries \((x,-y)\) and \((y,-x)\) in columns \(i,j\), all other entries zero. The matrix \(Z\) of those rows has \(Z^*Z=\Gamma\): each diagonal entry is \((m-1)(x^2+y^2)=1\), each offdiagonal is \(-2xy=-r\).

As in the companion's Gram-factorization construction, the columns of \(Z\) are the images of the given \(\psi_i\) under an isometry of their span. Pull back the standard coordinate projections to obtain a complete physical first-copy POVM (extend outside the span arbitrarily). Every outcome leaves exactly the two indicated labels, with unnormalized posterior weights \(x^2/m,y^2/m\) or their reversal. The sum of their binary harmonic weights is
\[
m(m-1)\frac{x^2y^2}{m(x^2+y^2)}
=\frac{r^2(m-1)^2}{4}.
\]
The known optimal adaptive binary discrimination protocol on the remaining \(N-1\) copies, for priors \(u,v\), has exact weighted error
\[
\frac{u+v-\sqrt{(u+v)^2-4uv\,r^{2(N-1)}}}{2}.
\]
This is the actual individual-copy adaptive Helstrom protocol of Acín et al., *Multiple-copy two-state discrimination with individual measurements*, PRA 71, 032338 (2005), doi:10.1103/PhysRevA.71.032338. Each binary conditional error divided by \(r^{2(N-1)}\) tends to \(uv/(u+v)\). Therefore the described first POVM and binary remainder give
\[
\limsup_{N\to\infty}L_N/r^{2N}\le(m-1)^2/4.
\]
Equation (A5) and the previous lower bound show equality, proving the first assertion. By the companion uniform collective asymptotic formula (1),
\[
\lim E_N/r^{2N}=C((1/m)_i)=\binom m2/(2m)=(m-1)/4.
\]
Dividing yields the claimed exact ratio \(m-1\).

## 4. Scope and priority

The negative phase of every unequal Gram entry is essential in (A2). No claim of the same coefficient for arbitrary phase or positive real equi-overlap ensembles is made. The one-separated-copy problem is genuinely different: in the simplex family its ratio remains \(\Theta(d/H_d)\), as established in the pinned companion §7, while the optimal fully individual ratio is now **exactly \(d\)**. The theorem is a whole parameter family, not a finite-dimensional numerical instance. It does not claim finite-copy optimality of the pair measurement. It also does not claim unequal Chernoff exponents, an arbitrary mixed-state result, or a solution to a distinct sequential-observer protocol on a single repeatedly disturbed copy. Arbitrary positive priors still satisfy (A2)--(A3), but we have not asserted a matching general-prior strategy.

The explicit November 2026 Zhang trine disproof is credited rather than counted as a new result. A bounded primary-literature search on regular-simplex, geometrically-uniform, and adaptive multicopy quantum discrimination located the known binary adaptive theorem, exact one/two-copy discrimination studies, and Zhang's precise trine-prefactor result; no matching exact negative-equi-overlap full-sequential theorem for all \(m,r\) was found. This is not an exhaustive priority claim. Retain both the pinned original note and this dated addendum, and obtain independent audit and strict physical verification before any public novelty/publication decision.

