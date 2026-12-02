# The sharp constant for Wang's abstract odd-moment problem

**Jaime Nistal, with OpenAI Codex.**

**Theorem.** Let $g$ tend to infinity through the odd integers. In the abstract
odd-moment relaxation defined by Chen Wang, the supremum $\gamma'_g$ satisfies
$$
\boxed{\displaystyle\lim_{g\to\infty,\ g\text{ odd}}
\frac{g^3\gamma'_g}{(\log g)^2}=1.}
$$

This proves the abstract-moment conjecture in Section 6 of Chen Wang,
*Asymptotic Spectral Bounds under Odd-Girth Constraints*,
[arXiv:2610.05172v1](https://arxiv.org/abs/2610.05172v1) (October 4, 2026).
The source established lower constant 1 and upper constant 10/7.
The new result is the matching upper constant 1. The proof also re-establishes
the known lower construction, hence the final Lean theorem has no unproved
source assumptions. This is not the general irregular-graph conjecture,
nor the separate regular-graph sharp constant.

## 1. Exact normalization and reduction

For odd $g=2n+1$, the source supremum is over all finite nonempty
real lists $x=(x_1,\ldots,x_N)$ with maximum $A$, minimum $B$, moments
$\sum_i x_i^{2j+1}=0$ for $0\le j<n$, and $Q=\sum_i x_i^2\le NA$.
The objective is $(A+B)/N$. For a nonzero feasible list the first moment
implies $B<0<A$. Multiplying any list of vanishing moments with $A>0$
by $NA/Q$ gives equality in the quadratic constraint, so its scale-invariant
objective is $A(A+B)/Q$.

For an upper bound, positive-objective lists can be normalized to minimum
$-1$. Put $a=A/(-B)>1$, and let $k=n-1=(g-3)/2$. We relax the first
moment and retain orders $3,5,\dots,2k+1$. For every fixed list length,
maximize $c=a(a-1)/Q$ with the designated top entry $a$; a compact feasible
set gives a maximizer. The first and second variation of the moment-constrained
objective yield the structural conclusions of Wang's Lemmas 3.2–3.4:
at a positive maximum the top entry is simple, and there are precisely
$k$ other distinct positive squared magnitudes
$$0<y_1<\cdots<y_k=1<y_0=a^2.$$
The residual multiplicities $m_j$ are at least 2, each nonzero square
has one sign, and signs alternate. The formal development proves the
actual compactness, tangent curves, stationarity, Hessian, minimal
support and sign alternation, rather than assuming these facts.

Write $W=Q/a^2$. Wang's Chebyshev top-entry estimate (3.41)–(3.44) is
$$
c\le\frac{\log^2(2W)}{2(2k-1)^2W},\qquad
\operatorname{arcosh}a\le\frac{\log(2W)}{2k-1}.
$$
If $W\ge2k$, this already suffices. Otherwise $a=1+o(1)$ and $Q=O(k)$.
It remains to find the sharp uniform lower bound $W\ge(1-o(1))k$.

## 2. New weighted splitting bound

Put $M_j=m_jy_j(y_0-y_j)$. The source splitting inequality (3.22), now
derived in Lean from the actual stationarity and interpolation, is
multiplied at each $j<k$ by $m_j(y_0-y_j)(1-y_j)/2$. This yields

$$
\frac12m_j(y_0-y_j)(1-y_j)
+\sum_{\ell\ne j}\frac{(1-y_j)(M_j+M_\ell)}{y_j-y_\ell}
\le \frac{Q(a+1)}2.
$$

Sum over $j<k$. An unordered pair of indices inside this range gives
$-(M_j+M_\ell)$, since the two denominators have opposite signs.
For pairs with $k$, the same contribution follows from $y_k=1$.
Thus the entire double sum is $-(k-1)\sum_jM_j$. Consequently

$$
\sum_{j<k}m_j(y_0-y_j)(1-y_j)
\le(k-1)Q(a+1+2a^2).
$$

For $y_j\le1/2$ the factors $(y_0-y_j)(1-y_j)$ are at least $1/4$;
for $y_j>1/2$, the sum of those $m_j$ is at most $2Q$.
In the nontrivial branch $W<2k$ the number $N_+$ of nonzero entries,
including multiplicities, is therefore $O(k^2)$; the checked
inequality gives $N_+\le369k^2$ once $a\le2$.

## 3. Weighted L1 extremality of the residual-root polynomial

Let $C(t)$ be the integer signed tail count of the original list,
for positive $t$:
$$C(t)=\sum_i\operatorname{sgn}(x_i)\mathbf1_{0<t\le|x_i|}.$$
Direct integration gives
$$\int t^{2\ell}C(t)dt=\frac1{2\ell+1}\sum_i x_i^{2\ell+1}=0
\quad(1\le\ell\le k).$$
Endpoint conventions are immaterial. The source minimal-support
argument and sign-change proof imply that $C$ has alternating signs on
the $k+1$ intervals cut out by the residual magnitudes; it is positive
in the top interval $(1,a)$, never zero on those open intervals, and
$1\le|C|\le N_+$ almost everywhere in $(0,a)$.

Let $P(y)=\prod_{j=1}^k(y-y_j)$. The sign of $P(t^2)$ agrees with
$C(t)$. For every other real monic polynomial $H$ of degree $k$,
the difference $H-P$ has degree below $k$, so the moment identities give
$\int t^2 C(t)(H-P)(t^2)dt=0$. Hence

$$
\int_0^a t^2|C(t)||H(t^2)|dt
\ge\int_0^a t^2C(t)H(t^2)dt
=\int_0^a t^2|C(t)||P(t^2)|dt.
$$

This is an exact weighted L1 minimization principle for the root polynomial.
It is the central new analytic observation replacing Wang's block estimates.

Compare with the shifted monic Chebyshev polynomial whose supremum on
$[0,a^2]$ is $2(a^2/4)^k$. The weighted L1 norm of $P(t^2)$ is at most
$2N_+(a^2/4)^k a^3/3$. Let $M$ be the maximum of $|P(t^2)|$ on
$[0,a]$. The derivative bound for a real polynomial of degree $d$ with
supremum $M$ on $[0,a]$ is $4Md^2/a$, obtained by the Chebyshev
endpoint derivative bound on the longer subinterval ending at the
derivative evaluation point. Apply it to $P(t^2)$, of degree $2k$.
There is a one-sided interval of length $a/(8(2k)^2)$ where
$|P(t^2)|\ge M/2$. The integral of $t^2$ on such an interval is at
least its length cubed divided by 3. Since $|C|\ge1$, this proves

$$\frac M6\left(\frac{a}{8(2k)^2}\right)^3
\le2N_+(a^2/4)^k a^3/3.$$

After rescaling to the monic polynomial
$p(z)=a^{-2k}P(a^2z)$ with roots $z_j=y_j/a^2\in[0,1]$, we obtain

$$\|p\|_{[0,1]}\le K4^{-k},\qquad
K=4N_+(32k^2)^3.$$

In particular $K$ has polynomial growth, uniformly over maximizers.

## 4. Mean of normalized roots

For fixed $r>1$ put $R=(r+2+r^{-1})/4>1$. By the Chebyshev
exterior extremal inequality on $[0,1]$,

$$
p(R)\le K4^{-k}\cosh(k\log r)\le K(r/4)^k.
$$

Each factor is positive and $\log(R-z_j)\ge\log R-z_j/(R-1)$.
Taking logarithms yields

$$
\sum_j z_j\ge(R-1)\big(k\log(4R/r)-\log K\big)
\ge\frac{(r-1)^2}{4r}\left(\frac{2k}{r+1}-\log K\right),
$$

because $4R/r=(1+r^{-1})^2$ and
$\log(1+r^{-1})\ge1/(r+1)$. At every fixed $r$, $\log K/k\to0$.
Then letting $r$ increase shows
$\liminf k^{-1}\sum_jz_j\ge1/2$, since
$(r-1)^2/[2r(r+1)]\to1/2$.
All these estimates hold uniformly over the finite list length.
Since $m_j\ge2$,

$$W=1+\sum_jm_jz_j\ge1+2\sum_jz_j\ge(1-o(1))k.$$

Substituting this in the source top-entry estimate gives
$$c\le(1+o(1))\frac{\log^2 k}{8k^3}
=(1+o(1))\frac{\log^2g}{g^3},$$
where $\log^2(2W)/W$ is decreasing for sufficiently large $W$.
This completes the new upper bound. The explicit finite inequalities,
all source dependencies, and formal assembly are documented in
[UPPER_PROOF.md](UPPER_PROOF.md).

## 5. Matching lower bound and equality

We also formally reconstruct the known lower bound in Wang Theorem 4.1.
Take $n=(g-1)/2$, $L=\log(2n)$, $\tau=L-8\log L$,
$a=\cosh(\tau/(2n))$, $b=1-L^4/(4n^2)$,
$H=\lceil2n/L^4\rceil$, $d=\lfloor2n/L\rfloor$.
For sufficiently large $n$ these are admissible. The weighted
polynomial norm $N(p)$ (weight 1 on $[0,b]$, $H$ on $[b,1]$)
and linear exterior functional $\ell(p)=\int_1^a p(t^2)dt$
satisfy $|\ell(p)|\le\Lambda N(p)$ with $\Lambda\le1/2$ by the
Chebyshev-U exterior L1 estimate and the squared Chebyshev cutoff.

Minimize $N(p)+\ell(p)$ on all monic real polynomials of degree $n$.
Coercivity and continuity guarantee attainment. Dominated
differentiation in every lower-degree direction gives the required
weighted sign orthogonality. The sign-factor argument forces $n$
distinct roots $t_i^2$ in $(0,1)$, and all roots are simple. The
minimizer's sup norm is at most $384Hn^2 4^{-n}$. Reflecting the
polynomial in $1/2$ and applying the root-mean estimate above gives
$\sum_i t_i^2\le(1/2+o(1))n$.

There are at most $79L^2$ roots with $t_i\ge b$; the elementary
factorization argument compares the absolute product on a shorter
lower interval with its value near the upper endpoint, using the
same exterior L1 estimate. Extend the weighted sign of the
minimizer by 1 on $(1,a)$ and 0 beyond $a$. The resulting finite
integer step function is the signed-tail function of an actual
finite real list, obtained by replacing each jump by the prescribed
number of entries with its magnitude and sign. Its odd moments
all vanish, including the first. It has one positive top entry $a$,
minimum at least $-1$, and squared sum
$$Q\le a^2+2\sum_i t_i^2+2(H-1)(79L^2+1)\le(1+o(1))n.$$
The explicit parameters give $a(a-1)\ge\tau^2/(8n^2)$ and
$\tau/\log g\to1$. Exact source scaling therefore yields
$$\gamma'_g\ge(1-o(1))\frac{\log^2g}{g^3}.$$
The detailed analytic construction, actual finite jump list,
root count and source assembly are in
[LOWER-ANALYTIC-PROOF.md](LOWER-ANALYTIC-PROOF.md),
[JUMP-AND-ROOT-COUNT-PROOF.md](JUMP-AND-ROOT-COUNT-PROOF.md), and
[SOURCE-LOWER-ASSEMBLY.md](SOURCE-LOWER-ASSEMBLY.md).

Together the two inequalities establish the boxed limit.

## Formal verification and attribution

The selected theorem is `WangMomentSharp.wang_abstract_sharp_limit`,
whose definition of `momentGamma n` is exactly the original finite-list
supremum at $g=2n+1$. [Challenge.lean](Challenge.lean) states it using
only Mathlib imports; [Solution.lean](Solution.lean) exposes the complete
proof. The proof uses standard Lean axioms only: propositional
extensionality, classical choice, and quotient soundness.

We credit Chen Wang for the original conjecture, the optimizer structural
reduction and splitting stability, and the previously established matching
lower result. The new weighted pair cancellation and weighted-L1
root-polynomial extremality yield the sharp upper constant. This resolves
the stated abstract problem, not whether graph spectra can realize these
extremizing lists or whether irregular graphs have the stronger
order $g^{-3}$ upper bound.
