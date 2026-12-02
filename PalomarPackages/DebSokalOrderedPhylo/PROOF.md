# Total positivity of the ordered phylogenetic-tree triangle and its reversal

**Jaime Nistal; mathematical discovery and formalization with Codex/AI.**

This answers both matrix assertions in Conjecture 4.17(a,b), Deb and Sokal, *Higher-order Stirling cycle and subset triangles: Total positivity, continued fractions and real-rootedness*, [arXiv:2507.18959v1](https://arxiv.org/html/2507.18959v1#S4.SS3), equation (4.39), published in SIAM Journal on Discrete Mathematics (DOI [10.1137/25M1782297](https://doi.org/10.1137/25M1782297)). Part (c) is not claimed.

## Theorem

Put $D_{0,0}=1$, $D_{n,0}=0$ for $n>0$, $D_{0,k}=0$ for $k>0$, and

$$D_{n,k} = \frac{(n+k)!}{k!}\binom{n-1}{k-1}\quad(n,k\ge1).$$

Let $D^{\rm rev}_{n,k}=D_{n,n-k}$ for $k\le n$, and $0$ otherwise. Every finite minor of $D$ and every finite minor of $D^{\rm rev}$ is nonnegative.

The source calls this total positivity (rather than strict positivity), and its Proposition 4.16 identifies $D_{n,k}$ as the number of phylogenetic trees with $n+1$ labeled leaves, $k$ internal vertices and linearly ordered children. We use that exact already-proved explicit formula.

## 1. Positive row operations

For a matrix $A$ with rows and columns indexed by nonnegative integers, call it TP up to row $N$ if every minor using rows through $N$ is nonnegative. If an index list is only weakly increasing, a repeated row makes its determinant zero, so this does not affect the positivity argument.

The operation adding row $i$ to the immediately following row $i+1$ preserves this property. Indeed, a selected minor that does not use row $i+1$ is unchanged. Otherwise multilinearity expresses the new determinant as its old determinant plus the determinant with row $i+1$ replaced by row $i$. That replacement preserves weak increasing order, so the second determinant is nonnegative (and is zero if row $i$ was already selected). Thus successive additions of each row into its successor prove that cumulative row summation

$$\mathcal C(A)_{n,k}=\sum_{j=0}^{n} A_{j,k}$$

preserves total positivity, including the property up to any finite row bound. This is the familiar elementary positive bidiagonal row operation, here proved directly for arbitrary minors so no rectangular Cauchy–Binet theorem is needed.

Likewise nonnegative row and column scaling, increasing column selection, and weakly increasing row selection preserve TP. A block matrix $1\oplus A$ is TP up to row $N+1$ whenever $A$ is TP up to row $N$. If only one of row zero and column zero is selected, the minor has a zero row or column; if both are selected, expand along the first row; if neither is selected, use the shifted minor of $A$.

## 2. The original triangle

Define

$$B_{n,k}=\binom{n+k}{2k},\qquad E_{n,k}=\binom{n+k+1}{2k+1}.$$

Pascal's identity gives $E=\mathcal C(B)$ and $B=\mathcal C(1\oplus E)$. More explicitly, $E_{0,k}=B_{0,k}$, $E_{n+1,k}=E_{n,k}+B_{n+1,k}$, $B_{n,0}=1$, $B_{0,k+1}=0$ and

$$B_{n+1,k+1}=B_{n,k+1}+E_{n,k}.$$

The zeroth row of $B$ is nonnegative. If $B$ is TP up to row $N$, so is $E=\mathcal C(B)$. Then $1\oplus E$ is TP up to row $N+1$, and its cumulative row sum $B$ is TP up to row $N+1$. Induction proves TP of $B$ in every finite order.

For positive $n,k$ the factorial formula is exactly

$$D_{n,k}=(n-1)!\,\frac{(2k)!}{k!(k-1)!}\,B_{n,k},$$

including its zero entries when $k>n$. Hence the positive-index submatrix of $D$ is obtained from a submatrix of $B$ by positive row and column scaling. The remaining row and column give the leading $1$ block. This proves Conjecture 4.17(a).

## 3. The reversed triangle

For $m,k\ge0$, define the rational coefficients

$$R_{m,k}=\binom m k\frac{\binom{m+1}k}{\binom{2m+2}k},\qquad
T_{m,k}=\binom m k\frac{\binom{m+2}k}{\binom{2m+3}k}.$$

They are zero for $k>m$ (in Lean division by zero is defined as zero, but the only possible zero denominators here already have zero numerators). The constant coefficients are both 1. Put

$$q_m=\frac{m+2}{2(2m+1)},\qquad r_m=\frac{m}{2(2m+3)}.$$

These are nonnegative. Direct binomial-ratio identities give, for $m\ge1$,

$$T_{m,k+1}=R_{m,k+1}+r_m T_{m-1,k},$$

and, for every $m\ge0$,

$$R_{m+1,k+1}=T_{m,k+1}+q_{m+1}R_{m,k}.$$

For example, putting $j=k+1$, when $1\le j\le m$,

$$\frac{T_{m,j}}{R_{m,j}}=\frac{(m+2)(2m+3-j)}{(m+2-j)(2m+3)},\quad\frac{T_{m-1,j-1}}{R_{m,j}}=\frac{j(2m+2)}{m(m+2-j)},$$

which proves the first identity. For $1\le j\le m+1$,

$$\frac{T_{m,j}}{R_{m+1,j}}=\frac{(2m+4)(m+1-j)}{(m+1)(2m+4-j)},\quad\frac{R_{m,j-1}}{R_{m+1,j}}=\frac{2j(2m+3)}{(m+1)(2m+4-j)},$$

which proves the second identity, also at $j=m+1$ because $T_{m,m+1}=0$. Outside these ranges all relevant coefficients vanish. The Lean proof derives these identities from elementary consecutive binomial-coefficient ratios and checks the zero cases separately.

Interleave these rows by setting $M_{2m,k}=T_{m,k}$ and $M_{2m+1,k}=R_{m+1,k}$. Let $w_{2m}=r_m$ and $w_{2m+1}=q_{m+1}$. Thus

$$M_{i+1,k+1}=M_{i,k+1}+w_{i+1} M_{\max(i-1,0),k},\qquad M_{i,0}=1,$$

with zeroth row $(1,0,0,\dots)$. This is also the recurrence for generating weighted matchings of prefixes of a path whose consecutive edge weights are $q_1,r_1,q_2,r_2,\ldots$: the last edge is either absent, or present and excludes its predecessor.

For **any** nonnegative weights $w$, this matching-prefix triangle is TP. Let $A_{i,k}=w_{i+1}M_{\max(i-1,0),k}$. The recurrence says

$$M=\mathcal C(1\oplus A).$$

If $M$ is TP up to row $N$, then $A$ is TP up to row $N$: its rows are a weakly increasing selection of rows of $M$ (the first two may coincide) and have nonnegative scaling factors. The block and cumulative-sum operations prove TP of $M$ up to row $N+1$. Start from its nonnegative zeroth row. This establishes TP of all $M$ and hence of $R$, which selects the odd rows together with row zero.

Finally, the original reversed coefficient formula satisfies the exact identity

$$D^{\rm rev}_{n,k}=\frac{(2n)!}{n!}R_{\max(n-1,0),k}.$$

For positive $n$ and $k<n$, this follows from the factorial expression and $\binom{n-1}{n-k-1}=\binom{n-1}{k}$. The unit zeroth row and all boundary zero entries also agree. This is a nonnegative row scaling of a weakly increasing row selection of $R$, and thus TP. Conjecture 4.17(b) follows.

## Formal verification and scope

The two exact public theorems are `OrderedPhylo.ordered_triangle_tp` and `OrderedPhylo.ordered_reversed_tp`. The solution uses only `propext`, `Classical.choice` and `Quot.sound`. The challenge defines total positivity via arbitrary finite increasing row and column index lists, equivalently all finite minors of an infinite matrix. All matrix arithmetic is over rationals, which is exact for these integer-valued entries and their sign comparisons.

Part (c) asks instead for coefficientwise Hankel total positivity of the sequence of row-generating polynomials. Ordinary numerical Hankel positivity is weaker than that condition. We make no assertion that parts (a,b) settle it.

## Prior work and priority

- Primary source: Deb–Sokal, arXiv:2507.18959v1, Proposition 4.16 and Conjecture 4.17. The SIAM journal version appeared on 25 November 2026. Equation (4.39) supplies the formula used here.
- [OEIS A357367](https://oeis.org/A357367) records this same triangle, the Deb–Sokal interpretation, the recurrence and related references. No solution of the positivity conjecture was located there.
- Two related papers linked by OEIS, Žigon Tankosič [arXiv:2508.04754](https://arxiv.org/abs/2508.04754) and Wang–Xin [arXiv:2507.15654](https://arxiv.org/abs/2507.15654), were screened for total positivity; no explicit resolution was found.
- Searches on 2 December 2026 for the quoted conjecture number, authors, ordered phylogenetic-tree total positivity and A357367 did not locate an earlier resolution of the exact two assertions. The elementary row-summation method is classical; novelty is claimed only for applying it to these conjectured matrices, not for the general row operations themselves. This is not an exhaustive priority guarantee or human peer review.
