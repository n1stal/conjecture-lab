# Sharp upper constant in Wang's abstract odd-moment problem

Source: Chen Wang, *Asymptotic Spectral Bounds under Odd-Girth
Constraints*, arXiv:2610.05172v1, §6. The conjecture is
\[
  \gamma'_g=(1+o(1))\frac{(\log g)^2}{g^3}
\]
as odd \(g\to\infty\). This is the new sharp upper-bound argument, using and crediting Wang’s reduction and splitting inequalities. The completed formalization re-establishes all these source lemmas and the new argument. See the final section for the complete checked scope.

## 1. Use the existing optimal-support reduction

Let \(k=(g-3)/2\). As shown in Wang §3, dropping the first moment does
not change the supremum, and one may work with maximizers over finite
lists of fixed length, normalizing the minimum to \(-1\). Wang's
Lemmas 3.2–3.4 show that a positive-objective maximizer has a simple
positive largest entry \(a=r_0>1\), and exactly \(k\) other distinct
nonzero magnitudes
\[
0<y_1=r_1^2<\cdots<y_k=r_k^2=1<y_0=a^2.
\]
The residual multiplicities \(m_j\) are integers at least 2, and the
signs alternate. Write \(m_0=1\), \(Q=\sum_{j=0}^k m_jy_j\),
\(W=Q/a^2\), and \(c=a(a-1)/Q\). His equation (3.22) states, for
\(1\le j<k\),
\[
1+2y_j\sum_{\ell\ne j}\frac{1}{y_j-y_\ell}
 +\frac{2}{m_j(y_0-y_j)}\sum_{\ell\ne j}
\frac{m_\ell y_\ell(y_0-y_\ell)}{y_j-y_\ell}
\le\frac{Q(a+1)}{m_j(y_0-y_j)(1-y_j)}.
\]
The sums are over residual indices \(1,\ldots,k\).

From his Chebyshev estimate (3.44),
\[
 c\le\frac{(\log(2W))^2}{2(2k-1)^2 W}.
\]
If \(W\ge2k\), this already gives at most half the desired leading
upper constant. Otherwise \(W<2k\), and his equation (3.43) gives
\(\operatorname{arcosh}a<\log(4k)/(2k-1)\), so \(a=1+o(1)\) and
\(Q=O(k)\). It suffices to prove \(W\ge(1-o(1))k\) in this second case,
uniformly over these maximizers.

## 2. New weighted summation bounds all nonzero multiplicities

Put \(A_j=m_jy_j(y_0-y_j)\) for \(1\le j\le k\). Multiply the splitting
inequality at \(j<k\) by \(m_j(y_0-y_j)(1-y_j)/2\). This gives
\[
\frac12 m_j(y_0-y_j)(1-y_j)
+\sum_{\ell\ne j}\frac{(1-y_j)(A_j+A_\ell)}{y_j-y_\ell}
\le\frac{Q(a+1)}2.
\]
Now sum over \(1\le j<k\). Each unordered pair \(j,\ell<k\) contributes
\[
(A_j+A_\ell)\frac{(1-y_j)-(1-y_\ell)}{y_j-y_\ell}
=-(A_j+A_\ell).
\]
The pairs involving \(k\), for which \(y_k=1\), contribute
\(-(A_j+A_k)\). The entire pair sum therefore simplifies exactly to
\(-(k-1)\sum_{\ell=1}^k A_\ell\). It follows that
\[
\sum_{j<k}m_j(y_0-y_j)(1-y_j)
\le (k-1)Q(a+1)+2(k-1)\sum_jA_j
\le (k-1)Q(a+1+2a^2).
\]
For every \(y_j\le1/2\), the factor \((y_0-y_j)(1-y_j)\ge1/4\), so
the sum of those multiplicities is \(O(kQ)\). For \(y_j>1/2\), their
sum is at most \(2Q\). Including the top entry, the number of **nonzero**
entries, counted with multiplicity, is therefore \(O(k^2)\) whenever
\(W<2k\). Zero coordinates do not matter.

## 3. A weighted L1 extremal polynomial

Wang's signed tail counting function
\[
C(t)=\sum_{|x_i|>t}\operatorname{sign}(x_i)
\]
changes sign at every residual magnitude and nowhere else on \((0,a)\).
It is positive between 1 and \(a\); the integers \(m_j\ge2\) and the
sign-change proof in Lemma 3.4 ensure that \(C\) never vanishes on any
open interval between the jumps. Thus, away from the finitely many
jump points,
\[
1\le |C(t)|\le N=O(k^2),\qquad
\operatorname{sign}C(t)=\operatorname{sign}P(t^2),
\quad P(y)=\prod_{j=1}^k(y-y_j).
\]
The moment identity is
\[
\int_0^a t^{2\ell}C(t)\,dt=0,\qquad \ell=1,\ldots,k.
\]
Change variables \(y=t^2\). With
\(w(y)=\sqrt y\,|C(\sqrt y)|\) on \([0,a^2]\), we get
\[
 \int_0^{a^2} R(y)\operatorname{sign}P(y)w(y)\,dy=0
 \quad(\deg R<k).
\]
Indeed the monomial \(R(y)=y^{\ell-1}\) yields twice the corresponding
moment integral. Hence for *any* monic real polynomial \(H\) of degree
\(k\), since \(H-P\) has degree less than \(k\),
\[
\int|H|w\ge\int H\operatorname{sign}P\,w
=\int P\operatorname{sign}P\,w=\int|P|w.
\]
This is the key new observation: the residual-root polynomial is a
weighted L1 extremal monic polynomial, and the weight is bounded above
and below by polynomially comparable multiples of \(\sqrt y\).

## 4. Asymptotic extremality in the uniform norm

Put \(L=a^2\); compare \(P\) with the scaled monic Chebyshev polynomial
\(H(y)=2(L/4)^kT_k(2y/L-1)\), whose uniform norm on \([0,L]\) is
\(2(L/4)^k\). Since \(\sqrt y\le w(y)\le N\sqrt y\),
\[
\int_0^L |P(y)|\sqrt y\,dy\le\frac43 N L^{3/2}(L/4)^k.
\]
Let \(M=\max_{[0,L]}|P|\). Markov's inequality on this interval yields
\(\|P'\|_\infty\le (2k^2/L)M\). On a one-sided interval of length
\(\ell=L/(4k^2)\) adjacent to some maximizer of \(|P|\), we then have
\(|P|\ge M/2\). Such an interval exists because \(\ell\le L/2\).
The integral of \(\sqrt y\) over any interval of length \(\ell\) within
\([0,L]\) is at least \((2/3)\ell^{3/2}\). Thus
\[
\frac{M}{3}\left(\frac{L}{4k^2}\right)^{3/2}
\le\int_0^L|P|\sqrt y\,dy,
\qquad M\le 32Nk^3(L/4)^k.
\]
In particular, rescale to the monic polynomial
\(p(z)=P(Lz)/L^k\) with roots \(z_j=y_j/L\in(0,1]\). Its uniform norm
satisfies \(\|p\|_{[0,1]}\le O(k^5)4^{-k}\), uniformly in the maximizer.

## 5. Elementary consequence for the average root

For fixed \(R>1\), expand \(p((x+1)/2)\) in the Chebyshev basis
\(T_0(x),\ldots,T_k(x)\). Each coefficient has absolute value at most
\(2\|p\|_{[0,1]}\), by the standard cosine Fourier coefficient formula
on \([0,\pi]\). Since \(T_j(2R-1)\le T_k(2R-1)\le
\exp(k\operatorname{arcosh}(2R-1))\) for all \(j\le k\), we obtain
\[
\frac1k\log p(R)\le-\log4+\operatorname{arcosh}(2R-1)+o(1).
\]
The error is uniform for every fixed \(R\), since the prefactor is
polynomial in \(k\). On the other hand, \(p(R)>0\) and
\[
\frac1k\log p(R)=\log R+\frac1k\sum_j\log(1-z_j/R)
\ge\log R-\frac{\frac1k\sum_j z_j}{R-1},
\]
where \(\log(1-u)\ge-u/(1-u)\) for \(0\le u<1\).
Combining gives
\[
 \liminf_{k\to\infty}\frac1k\sum_jz_j\ge
 (R-1)\big(\log(4R)-\operatorname{arcosh}(2R-1)\big).
\]
This holds for every fixed \(R>1\), and the right side tends to \(1/2\)
as \(R\to\infty\). For example
\[
\log(4R)-\operatorname{arcosh}(2R-1)
=-2\log\left(\frac{1+\sqrt{1-1/R}}2\right)
=\frac1{2R}+O(R^{-2}).
\]
Therefore \(\sum_jz_j\ge(1/2-o(1))k\). As every residual
multiplicity is at least 2,
\[
W=Q/a^2=1+\sum_jm_jz_j\ge1+2\sum_jz_j\ge(1-o(1))k.
\]
The conclusion is uniform (otherwise choose violating sequence of
maximizers and apply the same fixed-\(R\) estimate).

## 6. Finish the asymptotic constant

Substitute the improved bound \(W\ge(1-o(1))k\) into Wang's (3.44),
using that \((\log(2W))^2/W\) is decreasing for large \(W\). This gives
\[
c\le (1+o(1))\frac{(\log k)^2}{8k^3}
=(1+o(1))\frac{(\log g)^2}{g^3}.
\]
The same upper bound holds after taking the supremum over all list
lengths because the estimates are uniform, and Wang's Theorem 4.1
gives the matching lower bound. The conjectured constant is 1.

## Checked scope

The analytic argument above is fully kernel-checked. The actual Lean route
uses the original t-variable with weight t²|C(t)|, rather than performing
the change of variables; the resulting weaker polynomial prefactor
O(N k⁶) is more than sufficient. The finite quantitative form is

    sum_j y_j/a² >= ((r−1)²/(4r)) (2k/(r+1) − log(4N(32k²)³))

for every r>1, with the actual finite signed-tail moment identity.
All source structural assumptions in the exposition are proved from the
actual optimizer in the following modules, with no unproved prerequisites.

## Complete uniform upper bound, now verified from the actual finite-list model

The source proof prerequisites have now been formalized, not simply assumed:

- `MomentOptimizer`, `MomentRegularity`, `MomentPivot`, `MomentCurve`,
  `MomentFirstVariation`, `MomentStationarity`,
  `MomentStationaryData`, `MomentSecondVariation` and
  `MomentOptConditions`: actual compact fixed-length optimizer,
  distinguished top coordinate, full differentiable moment Jacobian,
  implicit-function tangent curves on the fixed minimum face,
  Lagrange multipliers and Hessian inequality, unique top and
  equal-square representative consistency; source Lemma 3.2.
- `MomentLagrange`, `MomentResidue`, `MomentSupport`,
  `MomentSupportAffine`, `MomentSupportCase1`,
  `MomentSupportCase2`, `MomentSupportCase2Residue`,
  `MomentMinimalSupport`: exact source Lemma 3.3 by algebraic
  interpolation, affine moment weights, nodal tangent inequalities and
  residue calculations.
- `MomentGroupedSupport`, `MomentGroupedConditions`,
  `MomentSortedResidual`, `MomentResidualSums` connect the individual
  list to distinct nonzero squares and multiplicities, transport the
  actual tangent Hessian, prove exact cardinality k+1, sort residual
  squares, and prove exact moment and second-moment fiber sums.
- `MomentSplitInterpolation`, `MomentSplitMomentRatio`,
  `MomentWeightedSplitting`, `MomentResidualSplit` derive the exact
  source splitting relation (3.22) from the actual optimal multiplier
  polynomial and Hessian. No unproved stationarity relation remains.
- `MomentOptimizerCore`, `MomentUniformMass`, `MomentUniformUpper`
  join the entire proof: in the branch W<2k, the source top-entry
  bound forces a≤2 eventually, Q≤8k, and the weighted splitting
  bound gives N_nonzero≤369k². Thus the actual norm comparison yields
  W≥1+2((r−1)²/(4r))(2k/(r+1)−log(C k⁸)) for every r>1, with
  C=4·369·32³. Together with the easy W≥2k branch, the proof
  of (1−ε)k≤W holds uniformly over every finite list length. Substitution
  in (3.44) (using an elementary monotonicity inequality for log²(2W)/W)
  gives the sharp upper constant 1. The numeric ratio limit for
  g=2k+3 is handled exactly, not by an asymptotic assertion.

The final theorem `WangMomentSharp.uniform_feasible_upper` quantifies
over all finite list lengths N and every feasible actual `x : Fin N → ℝ`.
For every ε>0, eventually in k,

    x_τ (x_τ−1) / Σ x_i² ≤ (1+ε) log²(2k+3)/(2k+3)³,

under the relaxed moments of orders 3,5,...,2k+1, minimum −1, and
distinguished top at least 1. This is stronger than the source upper
half because it does not need the first moment. It has passed Lean
with exactly the three standard axioms.

The exact source supremum bridge and Wang’s matching lower construction are now also completed and checked in the final package; see SOURCE-LOWER-ASSEMBLY.md and Solution.lean.
