# All-phase equi-overlap pure-state discrimination

Private mathematical extension, 4 December 2026. Research directed by Jaime
Nistal, substantial OpenAI Codex assistance. Group with the full all-prior
ratio-one classification and the independently kernel-replayed negative
family. This is not a separate filing. The extension is mathematically
audited; its new Lean source is a draft, not yet compiled.

## Result

Let \(\psi_1,\ldots,\psi_m\) be normalized pure states, with \(m\ge2\),
uniform prior, and \(|\langle\psi_i,\psi_j\rangle|=r\) for every \(i\ne j\).
Assume \(0<r<1\). All phases are arbitrary. Let \(E_N\) be the optimal
collective error on \(N\) copies, and \(L_N\) the optimal error using an
arbitrary adaptive finite-outcome POVM on each fresh copy with classical
history and no retained quantum system. Then
\[
 \lim_{N\to\infty} r^{-2N}E_N=(m-1)/4,\qquad
 \liminf_{N\to\infty} r^{-2N}L_N\ge(m-1)^2/4.
\]
If also \(r\le1/(m-1)\), the second limit exists with equality. In particular
\[
 \lim_{N\to\infty}L_N/E_N=m-1.
\]
Thus the exact sharp gap is phase independent throughout the complete
small-overlap regime. For larger \(r\), the lower inequality remains true;
no equality claim is made. A stronger arbitrary-prior lower potential
is given below. The positive/negative phase distinction does not affect
the uniform leading lower coefficient.

## Elementary phase-free lower potential

For a nonnegative unnormalized prior \(p\), define
\[
 M=\sum_i p_i,\quad C=\sum_{i<j}\frac{p_ip_j}{p_i+p_j},\quad
 G=\sum_{i<j}\frac{(p_ip_j)^2}{(p_i+p_j)^3},\quad
 B=\sum_{i<j}\sqrt{p_ip_j},\quad U=B^2/M.
\]
All zero denominators here have zero numerators and mean zero. For
any actual complete local measurement with child priors \(p^y\),
\(\sum_y p_i^y=p_i\) and
\(\sum_y\sqrt{p_i^yp_j^y}\ge r\sqrt{p_ip_j}\) by preservation
of the prior-weighted ket Gram and Cauchy--Schwarz. Hence
\(\sum B(p^y)\ge r B(p)\), and weighted Cauchy--Schwarz gives
\[
 \sum_y U(p^y)\ge r^2 U(p).
\]
For uniform prior, \(U=(m-1)^2/4\).

Choose a largest weight index \(w\), put \(a=\sqrt{p_w}\),
\(b=\sum_{i\ne w}\sqrt{p_i}\), and
\(X=\sum_{i<j,\ i,j\ne w}\sqrt{p_ip_j}\). Then \(B=ab+X\),
\(B\le m^2M\), \(a^2\le M\), and
\[
 U=\frac{(ab)^2+X(B+ab)}{M}\le b^2+2m^2X.
\]
The exact elementary terminal estimates from the strict foundational
package are, for every \(\delta>0\), with MAP error
\(e=M-p_w\),
\[
 b^2=e+2X,\quad e\le C+4G,\quad e\le2C,\quad
 2X\le2\delta m e+2\delta^{-3}G.
\]
The last inequality follows pairwise from
\(\sqrt{uv}\le\delta(u+v)+\delta^{-3}(uv)^2/(u+v)^3\)
and summing only minority pairs. Consequently
\[
 U\le A_\delta C+D_\delta G,\quad
 A_\delta=1+4\delta m(1+m^2),\quad
 D_\delta=4+2\delta^{-3}(1+m^2).                 \tag{1}
\]

For completeness, the rigorous horizon argument does not assume a
common infinite optimizer. Let \(F_k\) be the infimum of
\(r^{-2k}\sum C(p^h)\) over all actual k-copy local trees.
Pairwise one-copy weighted Cauchy--Schwarz shows \(F_k\) is
nondecreasing and normalized intermediate harmonic costs are
nondecreasing on each tree. For every \(r\in(0,1)\) there are constants
\(0\le\lambda<r^2\), \(c\ge0\) such that the normalized fourth costs
\(g_k=r^{-2k}\sum G(p^h)\) along any tree satisfy
\[
 g_{k+1}\le(\lambda/r^2)g_k+c(f_{k+1}-f_k),
 \qquad f_k=r^{-2k}\sum C(p^h).
\]
This follows by writing \(u=\sqrt{p_ip_j}/(p_i+p_j)\in[0,1/2]\),
using the exact harmonic deficit
\(\sum (p_i^y+p_j^y)(u_y-r u)^2\le
\sum h(p_i^y,p_j^y)-r^2h(p_i,p_j)\), and the scalar inequality
\(v^4\le\lambda u^4+c(v-ru)^2\). Both are already kernel-checked
in the strict foundation.

If \(\sup F_k=\infty\) the lower claim follows by taking large finite
prefixes. If \(F=\sup F_k<\infty\), choose a horizon-\(N\) policy with
\(f_N\le F+\epsilon\), and a fixed prefix \(J\) with
\(F_J>F-\epsilon\). Iterating the recurrence gives
\(g_N\le(\lambda/r^2)^{N-J}K+2c\epsilon\), with \(K\) bounded
independent of \(N\). Because every tree has
\(U(p)\le r^{-2N}\sum U(p^h)\), (1) implies
\(U(p)\le A_\delta(F+\epsilon)+D_\delta g_N\).
First \(N\to\infty\), then \(\epsilon\to0\), then \(\delta\to0\)
gives \(F\ge U(p)\).

To pass from normalized harmonic values to actual final MAP error,
the exact generic confusion-mass inequality from the foundation says
that, for every horizon-\(N\) policy and every \(J\le N\),
\[
 f_J \le
 \left(1+\frac{m(m-1)}4 r^{N-J}\right)
 r^{-2N} \operatorname{Err}(P).
\]
For any fixed \(J\), the parenthesis tends to 1. Taking the supremum
of finite prefix lower values proves
\(\liminf r^{-2N}L_N\ge F\ge U(p)\). Conversely, on near-optimal
harmonic policies \(e\le C+4G\) and the same recurrence show
\(\limsup r^{-2N}L_N\le F\) when finite. The uniform lower follows.

## Matching actual local upper, all phases

For uniform prior and \(r\le1/(m-1)\), put \(k=1/(m-1)\) and
choose real positive \(x,y\) with \(x^2+y^2=k,\ 2xy=r\).
For each ordered pair \((i,j)\), \(i\ne j\), make a row of
weighted amplitudes supported exactly on those two labels:
\[
 z_{ij,i}=x/\sqrt m,\qquad
 z_{ij,j}=y\,\Gamma_{ij}/(r\sqrt m).
\]
The reverse pair provides the other row, with conjugate phase
because \(\Gamma_{ji}=\overline{\Gamma_{ij}}\).
Each column has squared norm \((m-1)(x^2+y^2)/m=1/m\);
off-diagonal Gram entry is exactly
\(2xy\Gamma_{ij}/(mr)=\Gamma_{ij}/m\).
Thus this is a genuine complete measurement on the active physical
span, extended by a complementary effect. It is not a relaxation.
Every posterior is binary. The first harmonic sum is
\(r^2(m-1)^2/4\). For each such posterior the binary-optimal
fresh-copy strategy is unaffected by rephasing one of its two kets,
and therefore gives exact subsequent harmonic shrinkage \(r^2\)
and fourth shrinkage \(r^4\) per copy. With \(N-1\) subsequent
copies, normalized fourth costs vanish and the upper follows.

Equivalently, for each two-supported outcome of the existing
negative-real Gram construction, multiply its second label vector
by \(-\Gamma_{ij}/r\), leaving the first unchanged. For each fixed
pair, both orientations have exactly the same transformation of
their mutual inner product, and all inactive columns are zero.
All norms/posteriors are identical. This provides a particularly
light exact source bridge to the already verified binary/upper
lemmas.

## Collective asymptotic coefficient, arbitrary phases

The lower is the same generic confusion-mass lower with a one-step
collective measurement and overlap \(t=r^N\):
\[
 r^{-2N}E_N\ge
 \frac{(m-1)/4}{1+m(m-1)t/4}.
\]
For upper, the actual tensor-power Gram is the positive semidefinite
Hermitian matrix \(G_N=I+R_N\), whose offdiagonal entry has modulus
\(t\) and zero diagonal in \(R_N\). Its positive square root \(S_N\)
provides exact amplitude rows \(S_{N,ji}/\sqrt m\), which are
physical by the isometry bridge. For any eigenvalue \(1+\lambda\)
of \(G_N\) we have \(|\lambda|\le m^2t\) (for example bound its
Rayleigh quotient termwise on a normalized eigenvector).
The scalar identity
\[
 \sqrt{1+\lambda}-1-\lambda/2
 =-\tfrac12(\sqrt{1+\lambda}-1)^2
\]
and
\(|\sqrt{1+\lambda}-1|=|\lambda|/(\sqrt{1+\lambda}+1)
 \le|\lambda|\)
give a bound \(m^4t^2/2\) on every eigenvalue remainder, with no need
for nonsingular \(G_N\). Unitary conjugation and either Cauchy--Schwarz
or termwise bounding unitary entries gives
\[
 |(S_N)_{ij}-\tfrac12(G_N)_{ij}|\le m^5t^2/2,\qquad i\ne j.
\]
Choosing the row label as the decision, root-weighted wrong
probability is therefore at most
\((m-1)(t/2+m^5t^2/2)^2\). This proves the upper limit as \(t\to0\).
The exact finite bounds are intentionally conservative.

## Stronger arbitrary-prior lower (mathematical only)

A sharper phase-independent potential is
\[
 J(p)=\inf_{a_{ij}\ge0,\ a_{ii}=0,\ \sum_{j\ne i}a_{ij}=p_i}
   \sum_{i<j}\frac{p_ip_j}{a_{ij}+a_{ji}}.
\]
A zero numerator contributes zero; positive numerator with zero
denominator has extended value infinity. The row-simplex domain
is compact, lower semicontinuity gives a minimizer, and uniform
row splits give finite cost. For child minimizers \(a^y\), their
sum is feasible for the parent. Pairwise weighted Cauchy--Schwarz
and the fidelity inequality give
\[
 \sum_y \frac{p_i^yp_j^y}{a^y_{ij}+a^y_{ji}}
 \ge \frac{(\sum_y\sqrt{p_i^yp_j^y})^2}
 {\sum_y(a^y_{ij}+a^y_{ji})}
 \ge \frac{r^2p_ip_j}{\sum_y(a^y_{ij}+a^y_{ji})}.
\]
Zero cases follow from finiteness and \(r>0\). Thus
\(\sum J(p^y)\ge r^2J(p)\).
For the uniform prior, ordinary weighted Cauchy--Schwarz gives
\(J\ge B^2/M=(m-1)^2/4\), and equal allocations achieve equality.

For arbitrary priors choose the largest two weights \(p_w,p_z\).
Allocate each of those \((1-\delta)p_i\) to their mutual edge and
split \(\delta p_i\) evenly among all \(m-1\) partners;
other rows split evenly. Here \(0<\delta<1\).
If \(e'\) is the mass outside those two labels, the cost is at most
\[
 J(p)\le C(p)/(1-\delta)+m(m-1)e'/\delta .
\]
Indeed every non-distinguished pair has denominator at least
\(\delta(p_i+p_j)/(m-1)\), and its numerator ratio is bounded by
\((m-1)/\delta\) times an exceptional label's mass.
If \(p_z=0\) then \(e'=0\); otherwise for each exceptional \(j\),
\(G_{zj}\ge p_j^2/(8p_z)\), whence
\(p_j\le4\sqrt{CG}\) by \(p_z\le2C\).
Thus \(e'\le4(m-2)\sqrt{CG}\). Cauchy--Schwarz over histories
and the same near-optimal horizon recurrence give
\[
 \liminf r^{-2N}L_N\ge J(p).
\]

When \(r(m-1)\le1\), equal allocation \(p_i/(m-1)\) to each edge
produces an actual per-edge Gram block with overlap \(r(m-1)\)
and total row weights \(p_i/(m-1),p_j/(m-1)\). Choose the
binary-optimal realization of that block (including the identical
boundary \(r(m-1)=1\)); its first-step harmonic cost is
\(r^2(m-1)h(p_i,p_j)\). All subsequent measurements act on
binary posteriors. Hence the arbitrary-prior coefficient is
finite and at most \((m-1)C(p)\). No equality between these two
arbitrary-prior bounds is asserted.

## Prior work, audit and verification

The original Vienna OQP31 ratio-one proposal has the earlier
Yuxuan Zhang November 2026 trine disproof (author manuscript v1.1).
Binary equality is known (Acín--Bagan--Baig--Masanes--Muñoz-Tapia,
PRA 71, 032338, 2005). We do not claim first disproof of OQP31.
The general all-prior equality classification is a separate
mathematical theorem in the grouped manuscript; this companion
gives a sharp exact coefficient for the whole arbitrary-phase
small-overlap family. Bounded prior-literature search and
independent mathematical review do not constitute external referee
endorsement.

Independent APPT mathematical audit: PASS for the stronger
allocation \(J\) contraction and terminal estimate, the phase-independent
pair decomposition, arbitrary-prior upper, and the simpler \(U\) lower.
The new source draft must be independently compiled and semantically
checked before any formal verification claim.


Additional bounded primary-priority check: Gregory Fields, 2025 UCSD
dissertation, *Active Sampling for Efficient and Fair Information
Acquisition*, Ch. 2, reprinting Fields--Sangwan--Postlewaite--Guha--Javidi,
ITW 2024, *Sequential Hypothesis Testing of Quantum States*,
https://escholarship.org/content/qt24r8k26j/qt24r8k26j_noSplash_5774f13cd2520d3d6b6cb34027c59684.pdf .
This is related but uses only projective measurements and a sequential
stopping framework; its discussion pp. 48--50 does not give our exact
fixed-horizon arbitrary-POVM asymptotic prefactor. No matching prior
was identified in this bounded search.
