# Strong coefficient sign alternation for q-chromatic polynomials

**Jaime Nistal (with OpenAI Codex)**

The answer to Question (3) in Section 6 of Esme Bajo, Matthias Beck and Andrés R. Vindas-Meléndez, *q-Chromatic polynomials*, [arXiv:2403.19573v3](https://arxiv.org/html/2403.19573v3#S6) is affirmative for every finite simple graph.

## Theorem

Let $G=(V,E)$, $d=|V|$, with $[r]_q=1+q+\cdots+q^{r-1}$ and $[d]_q!=\prod_{r=1}^d[r]_q$. Let $\widetilde\chi_G(q,x)$ be the source's unweighted q-chromatic polynomial, characterized by

$$
\widetilde\chi_G(q,[t]_q)=\sum_{\substack{c:V\to\{1,\ldots,t\}\\c\ \mathrm{proper}}}q^{\sum_{v\in V}c(v)}.
$$

For every $j\ge0$,

$$
(-1)^{d-j}[d]_q!\,[x^j]\widetilde\chi_G(q,x)\in\mathbb Z_{\ge0}[q],
$$

where coefficients for $j>d$ are zero. The signs therefore alternate **coefficientwise in q**, not just as real functions of q. We also construct a single bivariate integer polynomial equal to $[d]_q!\widetilde\chi_G(q,x)$.

The proof uses cancellation by marked greedy forests and an elementary weighted coloring reciprocity identity, established directly by sorting proper colorings.

## 1. Inclusion-exclusion and marked subsets

For $A\subseteq E$, write $\mathcal C(A)$ for the connected components of $(V,A)$ and $k(A)=|\mathcal C(A)|$. Inclusion-exclusion over equal-colored edges gives

$$
q^{-d}\widetilde\chi_G(q,x)
=\sum_{A\subseteq E}(-1)^{|A|}
\prod_{C\in\mathcal C(A)}
\frac{1-(1-(1-q)x)^{|C|}}{1-q^{|C|}}.
$$

At $x=[t]_q$ a factor of size $s>0$ is $[t]_{q^s}$. All members of the component have a common zero-based color; the factor $q^d$ converts colors to the source convention $1,\ldots,t$. These evaluations uniquely determine the polynomial in $x$ for each $0<q<1$.

For a component of size $s$,

$$
\frac{1-(1-(1-q)x)^s}{1-q^s}
=\sum_{r=1}^s\binom{s}{r}\frac{(q-1)^{r-1}}{[s]_q}x^r.
$$

The binomial coefficient chooses a nonempty subset of the component. Multiplying across components and collecting $x^j$ corresponds exactly to choosing a marked subset $W\subseteq V$ of cardinality $j$ that meets every component of $(V,A)$. Thus after removing the positive monomial $q^d$, the desired signed coefficient is the sum over all $W$ of size $j$ of

$$
[d]_q!\sum_{\substack{A\subseteq E\\W\text{ meets every component of }(V,A)}}
(-1)^{d-j+|A|}\frac{(q-1)^{j-k(A)}}{\prod_{C\in\mathcal C(A)}[|C|]_q}.
\tag{1}
$$

It suffices to prove that each marked sum (1) has nonnegative integer coefficients.

## 2. Marked greedy forest and cancellation

Fix $W$ and an order on the edges. For each edge set $A$, scan edges in that order, initially treating every vertex as its own component. Accept an edge in $A$ exactly when it joins distinct current components and their union has at most one marked vertex. Let $B$ be the accepted set.

Every accepted edge merges distinct components, and no final component has more than one mark. If $W$ meets every component of $(V,A)$, each final component of $B$ has a mark: otherwise some edge of $A$ would join an unmarked final component to a different final component, because the containing component of $(V,A)$ has a mark. Such an edge would have had a markless endpoint component at its processing time and could not have been rejected. Therefore $B$ has $j$ components and $|B|=d-j$.

Group edge sets $A$ by their accepted set $B$. For a fixed valid output $B$, the greedy state at any edge is determined solely by the earlier edges of $B$. The rejected options are of two types:

* **Cycle options:** endpoints in the same final component of $B$.
* **Root options:** endpoints in distinct final components of $B$. Each endpoint's component at rejection already contained a mark, so each final endpoint component is marked.

All edge sets with output $B$ are exactly $B\cup C\cup R$, where $C$ and $R$ are arbitrary subsets of the respective option sets. An extra chosen edge must be rejected along the trajectory for $B$; conversely, rejected choices do not change that trajectory. Every member of the fiber satisfies the marking condition if and only if $B$ does. Cycle options never change the final component partition and each contributes only an extra sign $-1$ when selected. A fiber with a nonempty cycle-option set $C_0$ therefore contributes zero:

$$
\sum_{C\subseteq C_0}(-1)^{|C|}=(1-1)^{|C_0|}=0.
$$

In a remaining fiber, contract each component of $B$ to a vertex with weight equal to its size. The root options become the labeled edges of a loopless weighted graph $H$ on $j$ vertices of positive integer weights and total weight $d$. Parallel edge labels are allowed. Components of $B\cup R$ correspond to components of the selected edges $R$ in $H$, with weights preserved. Write $w(D)=\sum_{v\in D}w(v)$. The fiber contribution to (1) is

$$
[d]_q!\sum_{R\subseteq E(H)}(-1)^{|R|}
\frac{(q-1)^{j-k(R)}}{\prod_{D\in\mathcal C(R)}[w(D)]_q}.
\tag{2}
$$

The normalization sign $(-1)^{d-j}$ cancels the accepted-edge sign $(-1)^{|B|}$. We now prove that (2) is coefficientwise nonnegative for every finite loopless edge-labeled graph with positive integer weights.

## 3. Weighted stable coloring identity

For such $H$, put

$$
L_H(q)=\sum_{R\subseteq E(H)}(-1)^{|R|}
\prod_{D\in\mathcal C(R)}\frac{1}{1-q^{w(D)}}.
$$

For $0<q<1$, inclusion-exclusion and geometric series give the stable zero-based weighted proper coloring generating function

$$
L_H(q)=\sum_{\substack{f:V(H)\to\mathbb Z_{\ge0}\\f\ \mathrm{proper}}}q^{\sum_vw(v)f(v)}.
$$

This converges absolutely because every vertex weight is positive.

A permutation $\sigma=(v_1,\ldots,v_j)$ induces edge directions from earlier to later vertices. For each equivalence class of permutations inducing the same directions on all edge labels, fix a representative $\tau$. A proper coloring defines such a class by directing edges from smaller to larger color. Sort its vertices increasingly by color, with ties broken in **reverse** order of that class's representative. The resulting permutation $\sigma$ belongs to the same class.

Let $\varepsilon_1=0$, and for $i\ge2$, let $\varepsilon_i$ equal 1 if $v_{i-1}$ precedes $v_i$ in $\tau$, and 0 otherwise. This is exactly the condition that the adjacent color gap must be strictly positive to preserve the tie-breaking. The colors along $\sigma$ are obtained uniquely from arbitrary independent nonnegative gaps $g_i$ by

$$
f(v_i)=\sum_{h\le i}(g_h+\varepsilon_h).
$$

Conversely, each such gap sequence gives a proper coloring. If the endpoints of an edge tied, their entire intervening tie block would be in reverse-$\tau$ order, contradicting the fact that $\sigma$ and $\tau$ agree on the edge's direction. Both permutation and gaps are uniquely recoverable from the coloring.

Define the strictly decreasing positive suffix weights and complementary shifts by

$$
s_i=\sum_{h=i}^j w(v_h),\qquad
a(\sigma)=\sum_i\varepsilon_i s_i,\qquad
b(\sigma)=\sum_{i=2}^j(1-\varepsilon_i)s_i.
$$

The first suffix is $s_1=d$, and $\sum_i s_i=d+a(\sigma)+b(\sigma)$. The coloring exponent is $a(\sigma)+\sum_i g_i s_i$. Summing independent gaps gives

$$
L_H(q)=\sum_{\sigma}q^{a(\sigma)}
\prod_{i=1}^j\frac{1}{1-q^{s_i}}.
\tag{3}
$$

The equality on the interval $0<q<1$ identifies rational functions, by clearing denominators and the polynomial identity principle. Lean proves this continuation explicitly; evaluating (3) at $q^{-1}>1$ requires no convergence claim there.

## 4. Reciprocity and positive polynomial certificate

For every positive integer $r$,

$$
\frac{1}{1-q^{-r}}=\frac{q^r}{(q-1)[r]_q}.
$$

Evaluate both expressions for $L_H$ at $q^{-1}$ and multiply by $(q-1)^j/q^d$. On the inclusion-exclusion side, the component weights sum to $d$. On the permutation side, use the suffix exponent identity. The result is

$$
\sum_{R\subseteq E(H)}(-1)^{|R|}
\frac{(q-1)^{j-k(R)}}{\prod_{D\in\mathcal C(R)}[w(D)]_q}
=\sum_{\sigma}\frac{q^{b(\sigma)}}{\prod_{i=1}^j[s_i]_q}.
$$

After multiplication by $[d]_q!$, this is the explicit polynomial

$$
\sum_{\sigma}q^{b(\sigma)}
\prod_{\substack{1\le r\le d\\r\notin\{s_1,\ldots,s_j\}}}[r]_q
\in\mathbb Z_{\ge0}[q].
\tag{4}
$$

The suffix weights are distinct integers in $[1,d]$, so each denominator factor cancels a different q-factorial factor. The exponent $b(\sigma)$ is nonnegative. Each surviving greedy fiber is therefore a sum of products of q-integers with nonnegative exponents and coefficients; all other fibers vanish. This proves (2), then (1), then the theorem after multiplication by $q^d$ and summation over marked subsets.

The empty vertex set is included by the empty-sum and empty-product conventions. For $j>d$ there is no marked subset of size $j$, so the coefficient is zero.

## Formal verification and scope

The Lean model uses arbitrary finite Mathlib SimpleGraph types, actual proper colorings with values in Fin t, and the source exponent (f v).val+1. It proves existence and uniqueness of the q-chromatic polynomial at each real $0<q<1$ by the exact coloring evaluations, as well as one integer polynomial in q for each signed normalized coefficient. The second selected theorem constructs a single bivariate integer polynomial with all signs and source evaluations.

The source works over $\mathbb Q(q)[x]$. Agreement at infinitely many real q and infinitely many q-integers identifies the rational polynomial uniquely, so our formal evaluation characterization is equivalent to the source statement, not merely a numerical sign claim. No finite graph-order restriction, unproved reciprocity assertion, or numerical approximation is used.

Selected Lean theorems: QC.strong_alternating_exists and QC.normalized_qchromatic_bivariate.

## Source and novelty

Bajo, Beck and Vindas-Meléndez, [*q-Chromatic polynomials*, arXiv:2403.19573v3, §6, Question (3)](https://arxiv.org/html/2403.19573v3#S6). The source develops the q-chromatic framework, flats formula and q-reciprocity theorem; our proof derives the finite and stable coloring identities and marked-fiber cancellation. Exact phrase, author and coefficient-sign-alternation literature searches found no prior resolution. We answer Question (3) only: the distinct conjectures about distinguishing trees by the leading coefficient or stable principal specialization are not claimed solved.
