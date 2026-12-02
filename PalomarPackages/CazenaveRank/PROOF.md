# The rank inequality in Cazenave's Conjecture 6(iv)

Jaime Nistal (research with Codex)

**Original question.** Tristan Cazenave, *Lemmas and Conjectures in Spectral Graph Theory*, [arXiv:2611.03879v1, Section 7, Conjecture 6(iv)](https://arxiv.org/html/2611.03879v1#S7). We address only the second inequality. The first, edge-count inequality follows from earlier Randić-index bounds (see Elphick–Wocjan, [arXiv:1508.07950](https://arxiv.org/abs/1508.07950), Corollaries 1 and 7) and is not claimed here.

## Theorem

Let G be a finite simple undirected graph with n ≥ 2 vertices, none isolated. Write d(v) for the degree of v, A for its real adjacency matrix, r = rank(A), and

\[
R(G)=\sum_{uv\in E(G)}\frac{1}{\sqrt{d(u)d(v)}}.
\]

Then

\[
R(G)\ge \frac32\sqrt r + 1 - \frac32\sqrt2.
\]

For n ≥ 55 we prove the stronger R(G) ≥ (3/2)√r. In particular the proposed inequality holds on the original domain of connected graphs of order at least two.

## 1. Rank gives an adjacent permutation cover

A real symmetric matrix of rank r has a nonzero principal minor of order r. To see this, let λ₁,…,λₙ be its real eigenvalues, of which exactly r are nonzero. The coefficient of X^(n−r) in its characteristic polynomial is the signed product of those r eigenvalues, hence nonzero. The same coefficient is (−1)^r times the sum of all principal minors of order r. At least one is nonzero.

Apply this to A and let S be a set of r vertices with invertible principal submatrix. Expanding its determinant gives a permutation σ of S for which A[σ(v),v] is nonzero for every v∈S. Simplicity of the graph means σ has no fixed points, and each v is adjacent to σ(v). The cover need not consist of disjoint ordinary matching edges: cycles of any length at least two are allowed.

## 2. A charge inequality

Put x_v=√d(v). Let D be any upper bound on the degrees, H=√D. In the doubled Randić sum, each v∈S retains the contribution of its selected neighbor σ(v) and each of its other d(v)−1 neighbors has weight at least 1/(x_v H). Each uncovered vertex has sum at least x_v/H ≥ 1/H. Therefore

\[
2R\ge \sum_{v\in S} \left(\frac1{x_v x_{\sigma(v)}}+
\frac{x_v-1/x_v}{H}\right)+\frac{n-r}{H}.
\]

By permutation symmetry, the first sum equals the sum over v∈S of

\[
g(x_v,x_{\sigma(v)};H)=\frac1{x_vx_{\sigma(v)}}+
\frac{(x_v-1/x_v)+(x_{\sigma(v)}-1/x_{\sigma(v)})}{2H}.
\]

For x,y≥1 put z=√(xy)≥1. Since x+y≥2z and 1−1/(xy)≥0,

\[
(x-1/x)+(y-1/y)=(x+y)(1-1/(xy))\ge 2(z-1/z).
\]

Consequently g(x,y;H)≥1/z²+(z−1/z)/H.

This charge method is related to the matching-edge argument of Akbari, Ghasemi Nezhad, Ghazizadeh, Haslegrave and Tohidi, [arXiv:2402.12884v3, Theorem 8](https://arxiv.org/html/2402.12884v3); here the principal-minor permutation replaces the matching to handle the adjacency rank directly. A related later matching-number result is [Left to Solve PR #37560](https://github.com/lefttosolve2/open-math-agents/pull/37560), which gives an absolute-constant lower bound of order k^(2/3) in the matching number k. It is distinct from the precise adjacency-rank inequality studied here.

## 3. Small rank

Choose D=n−1. Every vertex's full row sum is ≥1/√(n−1), so 2R≥n/√(n−1)≥2, the latter inequality following from (√(n−1)−1)²≥0. Thus R≥1. If r≤2 the conjectured right-hand side does not exceed 1. This also covers all graphs on two vertices.

## 4. Every order n ≥ 55

Let H=√(n−1), s=√r. If r>0, the following identity holds for each z≥1:

\[
\begin{aligned}
Hz^2\left[r(1/z^2+(z-1/z)/H)+(n-r)/H-3s\right]
&=r(H+z^3-\tfrac{13}{4}z^2-z)\\
&\quad +z^2(H-\tfrac32s)^2+z^2.
\end{aligned}
\]

Since H≥22/3, the first term is nonnegative. Indeed, setting w=z−7/3,

\[
z^3-\tfrac{13}{4}z^2-z+\tfrac{22}{3}
=w^2(z+17/12)+w/6+1/108.
\]

For z≥1 this equals w²(z+17/12−1)+(w+1/12)²+1/432, which is positive. (See the exact algebraic certificate in Charge.lean.) Thus every covered pair satisfies

\[
g(x,y;H)\ge \frac{3s-(n-r)/H}{r}.
\]

Sum over the r pairs and add the uncovered term; 2R≥3√r. If r=0 nonnegativity suffices.

## 5. Uniform integer certificates for orders 3 through 54

All remaining comparisons use exact integers. To make the certificate transparent and reproducible, the arrays and verifier are in PolyCert.lean; the conversion from those integer comparisons to real inequalities is proved in RealBase.lean, RealCert2.lean, Threshold.lean and FiniteNumbers.lean.

Set K=100000 and Q=10000000. For 1≤D≤54 let L_D,C_D,B_D,T_D denote the entries of the arrays lower, bound, hub, root respectively. Put h=L_D/K, c=C_D/K, b=B_D/K, t=T_D/Q. The verified row conditions are:

- L_D²D≤K², so h≤1/√D.
- 0≤t≤25 and 2ht≥c.
- For P(z)=hz³−cz²−hz+1, P(t)≥25|P'(t)|.
- 2D B_D≤(D−1)K+2D L_D and C_D≤B_D.

For 1≤z≤25, expansion gives

\[
P(z)=(z-t)^2(hz+2ht-c)+P'(t)(z-t)+P(t)\ge0,
\]

as |z−t|≤25. Dividing by z² shows c≤1/z²+(z−1/z)h. Since z−1/z≥0, this bounds g below by c for every pair whose endpoint degrees do not exceed D (indeed z≤√D<25). Uncovered vertices still contribute at least h.

If a vertex has degree D, its incident pair charge is even larger: writing x=√D and y≥1 for the other root,

\[
g(x,y;\sqrt D)=\frac{D-1}{2D}+\frac{y+1/y}{2\sqrt D}
\ge\frac{D-1}{2D}+\frac1{\sqrt D}\ge b.
\]

If a maximum-degree vertex is in S, the permutation has two distinct pair indices involving it, namely itself and its predecessor. Their joint gain above the baseline is at least 2(b−c). If the vertex is outside S, its row contribution is at least 1, improving the uncovered baseline by 1−h.

For integers 2≤r≤n with 3≤n≤54, choose D=n−2 if there is no universal vertex and D=n−1 otherwise. The integer baseline is

\[
\operatorname{base}(r,n,D)=rC_D+(n-r)L_D.
\]

In the universal case add

\[
\operatorname{gain}(r,n,D)=
\begin{cases}2(B_D-C_D)&r=n,\\
\min(2(B_D-C_D),K-L_D)&r<n.
\end{cases}
\]

Let U_r be the upper array entry; U_r²≥K²r. Use J=141421, so J/K≤√2. Then threshold(r)=3U_r+2K−3J satisfies

\[
\frac{\operatorname{threshold}(r)}{K}\ge 3\sqrt r+2-3\sqrt2.
\]

The finite checker verifies base(r,n,n−2)≥threshold(r) for every pair in the specified range. In the universal case it verifies base+gain≥threshold except possibly when r=n≤9. This leaves just seven small-order universal-vertex cases. All computations are kernel-evaluated decidable integer inequalities, rather than unchecked floating-point estimates.

## 6. The seven remaining cases

Now 3≤n≤9, r=n, and a universal vertex u has degree D=n−1. Let a(v)=d(v)−1 for the other D vertices. These are the degrees in the induced graph after deleting u. Their sum is even. At most one is zero, since two leaves would both have to map to u under the full-rank permutation cover, violating injectivity.

Sort the internal degrees into a nondecreasing list a₁,…,a_D. The weights w_i=L_{a_i+1} are nonincreasing. Define Q_i as the sum of the a_i smallest weights among all D weights (including v's own weight is harmless in this relaxation). Every actual internal neighbor set has cardinality a_i, so its inverse-degree-root weights sum to at least Q_i/K. All hub edges are incident to u and every other vertex. Hence

\[
2K^2 R\ge 2L_D\sum_i w_i+\sum_i w_i Q_i.
\]

The list generator in SmallCert.lean enumerates all nondecreasing degree lists of length D with entries 0,…,D−1; it retains even sum and at most one zero. It proves that the expression above is at least K·threshold(D+1) for all such lists and every D=2,…,8. This includes nongraphical lists, so no necessary condition was omitted to make the verification easier. The formal graph-to-list, integer-weight and prefix-minimum lemmas establish that every graph in the remaining cases satisfies the computed bound.

The resulting lower bound is 2R≥3√r+2−3√2. Together with Sections 3–5 this proves the claimed inequality for all orders.

## Scope and verification

The proof uses no search over the entire unbounded graph space: Section 4 is an algebraic argument valid at every order at least 55, and the finite certificates check the fully quantified complementary range. The Lean endpoint uses the exact finite real adjacency matrix and counts every unordered edge once.
