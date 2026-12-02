# Lower construction: analytic ingredients

This is a formalized version of the established lower asymptotic, credited
to Chen Wang, [arXiv:2610.05172v1](https://arxiv.org/abs/2610.05172v1),
Theorem 4.1. The new mathematical result in this project is the matching
sharp upper constant. The lower proof changes some technical analytic
details to make a complete kernel-checked finite-list construction possible.

## Exterior integral estimate

For a real polynomial $Q$ of degree at most $m$ and $u\ge0$, we prove

$$
\int_1^{\cosh u}|Q(t)|\,dt\le
\frac2\pi(1+\log(m+1))e^{(m+1)u}\int_{-1}^1 |Q(t)|\,dt.
$$

Expand $Q=\sum_{j=0}^m c_j U_j$ in the Chebyshev basis of the second kind,
using triangular degree elimination and the leading coefficient $2^j$.
Since $U_j(\cos\theta)\sin\theta=\sin((j+1)\theta)$, elementary sine
orthogonality gives

$$
c_j\frac\pi2=\int_0^\pi Q(\cos\theta)\sin\theta
\sin((j+1)\theta)\,d\theta.
$$

Thus $|c_j|\le(2/\pi)\int_{-1}^1|Q(t)|dt$, by the substitution
$t=\cos\theta$. On $[1,\infty)$, $U_j\ge0$ and
$T'_{j+1}=(j+1)U_j$, with $T$ the Chebyshev polynomial of the first kind.
Therefore

$$
\int_1^{\cosh u}U_j(t)dt
=\frac{\cosh((j+1)u)-1}{j+1}
\le\frac{e^{(m+1)u}}{j+1}.
$$

Summing and using $\sum_{j=1}^{m+1}1/j\le1+\log(m+1)$ gives the claimed
estimate. This uses Chebyshev-U rather than the source's Legendre kernel,
at the cost of a harmless logarithmic factor.
Formalized in `MomentLowerChebU` and `MomentLowerExterior`.

## Weighted dual estimate

For $0<b\le1$, $H>0$, and $a=\cosh u$ with $u\ge0$, let

$$
N(p)=\int_0^b|p(t^2)|dt+H\int_b^1|p(t^2)|dt,
\quad \ell(p)=\int_1^a p(t^2)dt,\quad J(p)=N(p)+\ell(p).
$$

Use the nonnegative even cutoff
$h(t)=T_d(t/b)^2/T_d(1/b)^2$. The denominator is positive, since
$T_d(x)=\cosh(d\operatorname{arcosh}x)\ge1$ for $x\ge1$.
The cutoff is at most $T_d(1/b)^{-2}$ on $[0,b]$, at most 1 on $[0,1]$,
and at least 1 on $[1,\infty)$. If $\deg p\le n$, apply the exterior
estimate to the even polynomial $Q(t)=p(t^2)h(t)$, of degree at most
$2(n+d)$. We obtain $|\ell(p)|\le\Lambda N(p)$ where

$$
\Lambda=\frac4\pi(1+\log(2(n+d)+1))
e^{(2(n+d)+1)u}\max\{H^{-1},T_d(1/b)^{-2}\}.
$$

The explicit parameters in [SOURCE-LOWER-ASSEMBLY.md](SOURCE-LOWER-ASSEMBLY.md)
give $\Lambda\le1/2$ eventually. Formalized in `MomentLowerDual`
and `MomentLowerDualParams`.

## Actual minimizer and sign orthogonality

When $\Lambda<1$, $J(p)\ge(1-\Lambda)N(p)$. On the real coefficient
space of dimension $n+1$, $N$ is continuous and positive on its unit
sphere: a nonzero polynomial has finitely many roots, so its absolute
value has positive integral on $[0,b]$. By compactness the minimum
of $N$ on the unit sphere is $c>0$. Homogeneity gives $N(p)\ge c\|p\|$
for the coefficient norm. Thus $J$ is coercive on the closed affine
space of monic polynomials of degree $n$. A sufficiently large compact
ball contains a global minimizing point, by continuity. This is
`MomentLowerMin.lower_minimizer`.

If $p$ is the minimizer and $\deg q<n$, then $p+\varepsilon q$ remains
monic. The derivative of $|p(t^2)+\varepsilon q(t^2)|$ at zero is
$\operatorname{sgn}(p(t^2))q(t^2)$ except at the finitely many zeros of
$p(t^2)$. The difference quotient is bounded by $|q(t^2)|$ using the
absolute-value Lipschitz inequality. Dominated differentiation and
minimality give

$$
0=\int_0^b\operatorname{sgn}(p(t^2))q(t^2)dt+
H\int_b^1\operatorname{sgn}(p(t^2))q(t^2)dt+\ell(q).
$$

The zero convention for the sign at finitely many endpoints does not
alter the integral. This is `MomentLowerDerivative.lower_first_variation`.

Now split off real roots of odd multiplicity inside $(0,1)$. A polynomial
with no roots on that interval has constant sign, by continuity. By
inductively removing two copies of any repeated linear factor and
retaining one factor from each surviving simple root, there is a
nonzero polynomial $q$ with degree at most $n$, equal up to sign to a
product of distinct linear factors in $(0,1)$, that has the same sign
as $p$ wherever $p$ does not vanish in $(0,1)$. Its monic product
divides $p$. If the degree were below $n$, the first variation would
give $J(q)=0$ because the two weighted integrals are exactly $N(q)$.
But $J(q)\ge(1-\Lambda)N(q)>0$. Thus there are $n$ distinct roots in
$(0,1)$ and the full monic product equals $p$.

Write these roots as $t_i^2$, $0<t_i<1$. Then for every $j<n$, the
first variation yields the weighted sign orthogonality of
$p(t^2)=\prod_i(t^2-t_i^2)$ against $t^{2j}$, with the exterior
integral from 1 to $a$. This is `MomentLowerSimple.lower_minimizer_orthogonal`.
The actual finite integer jump-list construction, root-sum bound,
endpoint-root count, and final source scaling are detailed in
[JUMP-AND-ROOT-COUNT-PROOF.md](JUMP-AND-ROOT-COUNT-PROOF.md)
and [SOURCE-LOWER-ASSEMBLY.md](SOURCE-LOWER-ASSEMBLY.md). Every component
is formalized in the final Lean source closure.
