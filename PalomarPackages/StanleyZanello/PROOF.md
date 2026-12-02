# Stanley–Zanello's asymptotic unimodality conjecture

**Jaime Nistal; mathematical research and formalization by OpenAI Codex agents.**

## Statement and scope

Richard P. Stanley and Fabrizio Zanello, *A generalization of a 1998 unimodality conjecture of Reiner and Stanton*, [arXiv:1711.10033v2](https://arxiv.org/abs/1711.10033v2), Conjecture 1.1(iv) (Journal of Combinatorics 11 (2020), 111–126, [DOI](https://doi.org/10.4310/JOC.2020.v11.n1.a5), p. 112), ask whether for every fixed integer \(k\ge5\) and all sufficiently large \(m\) (depending only on \(k\)), the symmetric polynomial
\[
\binom{m}{k}_q-
q^{k(m-b)/2+b-2k+2}\binom{b}{k-2}_q
\]
is coefficientwise nonnegative and unimodal for all integers
\[
k-2\le b\le \frac{km-4k+4}{k-2},\qquad kb\equiv km\pmod 2,
\]
apart from \(b=(km-4k+2)/(k-2)\) when this is integral.

This generalizes Reiner and Stanton, *Unimodality of Differences of Specialized Schur Functions*, Journal of Algebraic Combinatorics 7 (1998), 91–107, Conjecture 9 ([DOI](https://doi.org/10.1023/A:1008623312887)). We do not claim the separate all-parameter 1998 formulation. We prove exactly this asymptotic assertion, for every \(k\ge5\), including the failure at the exceptional shift. The bound on \(m\) is independent of \(b\). This is not a proof that every sufficiently small value of \(m\) satisfies it. The original paper proves its lower-width cases, including part (iv) for \(k=5\). Koutschan, Uncu and Wong, *A Unified Approach to Unimodality of Gaussian Polynomials*, [arXiv:2302.04067v2](https://arxiv.org/abs/2302.04067v2), cover widths six and seven. Our argument handles arbitrary width simultaneously.

Write \(A=m-k\), \(h=k-2\), \(B=b-h\), and
\[
s=\frac{kA-hB}{2}.
\]
Thus \(A,B,s\) are nonnegative integers, the excluded value is \(s=1\), and the two shifted polynomials have the same symmetry center \(kA/2\).

## 1. First differences

Let \(P_k(t)\) count nonnegative integer solutions of
\[
2x_2+3x_3+\dots+kx_k=t,
\]
and put \(P_k(t)=0\) if \(t<0\). The Gaussian binomial is
\[
Q_{k,A}(q)=\prod_{i=1}^k\frac{1-q^{A+i}}{1-q^i}.
\]
The coefficient \(D_k(A,r)\) of \(q^r\) in \((1-q)Q_{k,A}(q)\)—the first difference of consecutive coefficients—is
\[
D_k(A,r)=\sum_{S\subseteq\{1,\dots,k\}}(-1)^{|S|}
P_k\left(r-\sum_{i\in S}(A+i)\right).
\]
Because both shifted terms are symmetric about the same center, it is enough to prove
\[
D_k(A,r)\ge D_h(B,r-s)\qquad(0\le2r\le kA).
\tag{1}
\]
The zeroth difference is included, with coefficients at negative degrees taken to be zero.

### The initial range

If \(r\le A\), the numerator factors have not yet contributed, so \(D_k(A,r)=P_k(r)\). Since \(kA=2s+hB\le k(s+B)\), we have \(r-s\le B\). Consequently the comparator also equals \(P_h(r-s)\). It vanishes if \(r-s<0\); otherwise embed a solution with parts \(2,\dots,h\) into the larger system and append a fixed partition of \(s\) into twos and threes. Such a partition exists for every nonnegative integer other than one. This proves (1) whenever \(r\le A\).

## 2. A centered two-term restricted-partition estimate

For each fixed \(k\ge5\), there exist constants \(a_k>0\), \(C_k\ge0\) such that for every integer \(t\)
\[
\left|P_k(t)-a_k(t+c_k)_+^{k-2}\right|
\le C_k(t_++1)^{k-4},\qquad
c_k=\frac12\sum_{i=2}^k i=\frac{(k-1)(k+2)}4.
\tag{2}
\]
Here \(x_+=\max(x,0)\).

A direct proof is available from residue decomposition. Take \(L=\mathrm{lcm}(2,\dots,k)\). Write each coordinate uniquely as \(x_i=(L/i)y_i+z_i\), where \(0\le z_i<L/i\), and put \(H=\sum i z_i\). For \(t\) larger than every possible \(H\),
\[
P_k(t)=\sum_{z:H\equiv t\; (\bmod L)}
\binom{(t-H)/L+k-2}{k-2}.
\tag{3}
\]
Residue fibers have equal cardinality, as translating the cyclic coordinates for weights two and three gives all residues. Moreover, fixing any one coordinate \(z_i\) leaves equal residue fibers: either the consecutive pair \(2,3\) or \(4,5\) is disjoint from that coordinate and can generate the same cyclic translation. Hence the average of \(H\) in each fiber is exactly \(\sum_{i=2}^k (L-i)/2\). Expanding the binomial in (3) through its two largest-degree terms gives
\[
a_k=\frac1{k!(k-2)!},\qquad
P_k(t)=a_k(t+c_k)^{k-2}+O_k(t^{k-4}).
\]
Indeed the average shift is \((k-1)L/2-\sum(L-i)/2=c_k\). Lower terms have bounded coefficients in finitely many residue classes. The finitely many small nonnegative \(t\) and the negative interval \(-c_k<t<0\) can be absorbed into the constant, proving (2).

**Lean implementation.** The formal proof uses an equivalent induction rather than a general cyclic-fiber argument. At \(k=5\), it certifies cubic quasi-polynomials for each residue modulo 60 by verifying their two exact recurrence identities and initial values. This proves the polynomial identities for all \(t\), not just the sampled residue representatives. The leading cubic and quadratic coefficients prove
\[
|P_5(t)-(t+7)^3/720|\le2000(t+1).
\]
For the step \(k\to k+1\), use
\[
P_{k+1}(t)=\sum_{j=0}^{\lfloor t/(k+1)\rfloor}P_k(t-(k+1)j).
\]
If \(d=k+1\), \(p=k-2\), the binomial expansion shows
\[
(x+d/2)^{p+1}-(x-d/2)^{p+1}
=d(p+1)x^p+O_k((x+1)^{p-2})
\]
for \(x\ge0\). The expansion cancels every even power of \(d/2\); after the linear term, the highest remaining power of \(x\) is \(p-2\). Substitute \(x=t-jd+c_k\), sum the central difference telescopically, and bound the final endpoint by a constant. The previous error summed over at most \(t+1\) terms is also \(O_k((t+1)^{k-3})\). This yields (2) for \(k+1\) with \(c_{k+1}=c_k+d/2\), positive coefficient \(a_{k+1}=a_k/(d(p+1))\), and the required one-higher error exponent. The proof is entirely finite algebra and inequalities.

## 3. The centered spline approximation

Set
\[
M=A+(k+1)/2,\qquad X=r+c_k,\qquad
\varepsilon_S=\sum_{i\in S}(i-(k+1)/2).
\]
Then
\[
r-\sum_{i\in S}(A+i)+c_k=X-|S|M-\varepsilon_S.
\]
The errors in applying (2) to every subset term are bounded by a constant times \(M^{k-4}\), uniformly for \(0\le2r\le kA\). This is because all restricted-partition arguments are at most \(r\), while the number of subsets is exactly \(2^k\), fixed in \(A\).

Reflect the subset indices via \(i\mapsto k+1-i\). Reflection preserves cardinality and changes the sign of \(\varepsilon_S\). The binomial expansion (with the trivial bounded-interval estimate near zero) gives, for bounded \(e\) and \(p=k-2\),
\[
\left|(z+e)_+^p+(z-e)_+^p-2z_+^p\right|
\le C(k)(z_++1)^{p-2}.
\]
Averaging every term with its reflected counterpart therefore replaces the shifted positive power by its unshifted power with error \(O_k(M^{k-4})\). Grouping by subset cardinality gives
\[
D_k(A,r)=a_kM^{k-2}S_k(X/M)+O_k(M^{k-4}),
\tag{4}
\]
uniformly over the full lower half, where
\[
S_k(x)=\sum_{j=0}^k(-1)^j\binom{k}{j}(x-j)_+^{k-2}.
\]

The centering is essential: the midpoint calculation is
\[
X\le \frac{kA}{2}+c_k=\frac{kM}{2}-\frac12.
\tag{5}
\]
The half-unit margin is exact. Retaining only the leading uncentered asymptotic of \(P_k\) would lose this margin in the error.

## 4. Strict spline growth up to the center

Let
\[
f_n(x)=\frac{1}{(n-1)!}\sum_{j=0}^n(-1)^j\binom nj(x-j)_+^{n-1}
\]
be the density of the sum of \(n\) independent uniform variables on \([0,1]\). It is supported on \([0,n]\), symmetric about \(n/2\), and satisfies
\[
f_n'(x)=f_{n-1}(x)-f_{n-1}(x-1) \qquad(n\ge3).
\]
These facts follow also directly by the convolution recurrence. The triangular density \(f_2\) is strictly increasing on its left half. By induction, for \(0<x<n/2\), the argument \(x\) is closer to the center of \(f_{n-1}\) than \(x-1\) (and if an endpoint is outside support, the zero value is smaller), so \(f_n'(x)>0\). At the center, symmetry gives \(f_n'(n/2)=0\). For \(n\ge5\), differentiating once more yields
\[
f_n''(n/2)=-2f_{n-1}'(n/2-1)<0.
\]
Since \(f_k'=S_k/(k-2)!\), there is some \(\eta_k>0\) such that
\[
S_k(x)\ge\eta_k(k/2-x)\qquad(1/2\le x\le k/2).
\tag{6}
\]
Indeed the quotient is continuous and positive away from the center, and its limit there is \(-S_k'(k/2)>0\). Equivalently, derivative continuity proves the bound on a small center interval and compactness supplies a positive minimum on the remainder.

## 5. The remaining range and uniform threshold

For \(A\le r\le kA/2\), \(X/M\ge1/2\) and (5)–(6) imply \(S_k(X/M)\ge\eta_k/(2M)\). From (4), for suitable fixed \(E_k\ge0\),
\[
D_k(A,r)\ge
\left(\frac{a_k\eta_k}2M-E_k\right)M^{k-4}.
\tag{7}
\]
On the other side, \(P_h(t)\le(t+1)^{h-2}\) for \(t\ge0\), since fixing the first \(h-2\) coordinates determines the remaining one. Thus the comparator's inclusion-exclusion formula gives
\[
|D_h(B,r-s)|\le2^h(r+1)^{h-2}\le F_k M^{k-4}.
\tag{8}
\]
Both constants depend only on \(k\); there is no dependence on \(B\), \(s\), or \(r\). Choosing a single sufficiently large integer \(A\) so \(a_k\eta_kM/2>E_k+F_k\), (7)–(8) prove (1) throughout the remaining range. Together with the initial range, this proves the conjectured nonnegativity and unimodality for every allowed parameter pair other than \(s=1\).

Finally, \(s=1\) yields initial coefficients \(1,0,1\) once \(A\ge2\): the first differences at degrees one and two are respectively \(-1\) and \(+1\). This proves non-unimodality at exactly the excluded shift and completes the original assertion.

## Verification

The Lean development formalizes the exact coefficient formula, the initial comparison, residue-certified asymptotic and its general algebraic induction, centered reflection estimate, strict spline growth, and the uniform final comparison. This proof is unconditional. The only allowed axioms are Lean's standard propositional extensionality, classical choice and quotient soundness. The mathematics was generated and checked by AI systems; this is not a claim of human peer review or endorsement by the original authors.
