# Finite sharpening and optimizing the ground size

This addendum uses the notation of the accompanying manuscript. Let \(d=\log_2m,\ L=d/2,\ c_0=1/\ln 2\). For clarity, \(\ell\) is fixed and positive.

### A finite, additive error bound

Tangent convexity of \(x\log_2 x\) at \(m>0\), interpreted continuously at zero, says
\[
 r\log_2r\ge m d-(m-r)(d+c_0).
\]
For \(0<r\le m\), a one-line proof is \(\ln(m/r)\le m/r-1\); the endpoint \(r=0\) follows directly. Therefore the trimmed family in the trimmed Reimer inequality has
\[
 \sum_{\mathcal R}|A|\ge mL-(m-r)(d+c_0)
\]
including \(r=0\), when the right side is nonpositive. For convenience extend the size variable on all \(m\) original rows by setting it to zero on the discarded \(n-1\) rows; this does not change its total or its \(\ell\)-fold weight.

For every \(L\ge0,\ k\in\mathbb Z_{\ge0}\), the falling factorial estimate and the supporting line at \(L\) to \(x^\ell\) on \(x\ge0\) give
\[
 \ell!\binom{k}{\ell}\ge\ell L^{\ell-1}(k-\ell+1)-(\ell-1)L^\ell.
\]
This holds even if \(k<\ell\). Summing on all padded rows gives the explicit unconditional finite bound
\[
 w_\ell(\mathcal F)\ge \binom n{\ell+1}+
 \frac{mL^\ell}{\ell!}
 -\frac{L^{\ell-1}}{(\ell-1)!}
       [(\ell-1)m+(n-1)(d+c_0)].                                      \tag{A}
\]
Here \(n\ge1\). For \(n=0,m\ge2\) no family exists. In particular
\(w_1\ge \binom n2+md/2-(n-1)(d+c_0)\), so
\(w_1/n\ge\sqrt{md}-d-c_0-\tfrac12\), by arithmetic-geometric mean.

### An explicit relative error for all n

Let \(P=mL^\ell/\ell!\), \(Q=n^{\ell+1}/(\ell+1)!\). If \(d\ge2,\ m\ge d^3\), then
\[
 w_\ell(\mathcal F)\ \ge\
     (1-3\ell(\ell+1)/d)\,(P+Q).                                      \tag{B}
\]
There is no unspecified parameter in (B). The hypotheses automatically hold for all integer \(m\ge1024\), since \(2^{10}>10^3\) and the function \(2^x/x^3\) increases on \([10,\infty)\).

Indeed \(n\ge d\) and the same supporting-line estimate at \(L=n\), for \(\ell+1\), gives \(\binom n{\ell+1}\ge Q(1-\ell(\ell+1)/n)\). In (A) the summand involving \((\ell-1)m\) costs \(2\ell(\ell-1)P/d\). If \(n\le m/d\), the remaining cost is at most \(4\ell P/d\), since \(c_0<2\le d\). Otherwise \(n>m/d\ge d^2\), and this cost divided by \(Q\) is at most
\[
 \frac{(\ell+1)!L^{\ell-1}\,2nd}{(\ell-1)!\,n^{\ell+1}}
 \le 2\ell(\ell+1)(d/n)^\ell\le 2\ell(\ell+1)/d .
\]
Combining with the staircase loss proves (B).

### The minimum possible mean degree

The expected number of members containing a uniformly chosen \(\ell\)-subset of the ground set is \(w_\ell/\binom n\ell\). For \(m\to\infty\), uniformly \(n\ge d\to\infty\), this is at least
\[
 (1-o_\ell(1))\left[\frac{m(d/2)^\ell}{n^\ell}+\frac{n}{\ell+1}\right].
\]
The bracketed expression is minimized over positive real \(n\) at
\[
 n_*=\big[\ell(\ell+1)\,m(d/2)^\ell\big]^{1/(\ell+1)};
 \qquad \min=n_*/\ell .
\]
Use the nearest integer to \(n_*\); it lies between the feasible limits \(\lceil d\rceil\) and \(m+1\) for large \(m\). The construction in Falgas-Ravry’s Theorem 9 is defined for every satisfiable pair, and all such integers are realizable (see §3 of that paper). Its corresponding upper bound is asymptotic to the displayed expression. This yields the sharp leading constant in Falgas-Ravry’s [Corollary 11](https://doi.org/10.37236/582); in particular, the infimum of the mean element degree of a separating \(m\)-row family is asymptotic to \(\sqrt{m\log_2m}\). This is a consequence of the same theorem, not a separate discovery.

The finite lower bounds (A) and (B) are kernel checked. The last optimization is a mathematical consequence, with its upper bound supplied by the published construction; no machine verification of that construction is asserted.
