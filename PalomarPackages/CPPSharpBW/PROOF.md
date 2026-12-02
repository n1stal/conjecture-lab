# An unconditional sharpened Björner–Wachs inequality for order polynomials

**Jaime Nistal**, with OpenAI Codex (AI research and formal verification)

## Original question and result

Chan, Pak and Panova, *Effective poset inequalities*, SIAM Journal on Discrete Mathematics **37** (2023), 1842–1880 ([DOI](https://doi.org/10.1137/22M1532317), [arXiv:2205.02798v3, §4.6](https://arxiv.org/html/2205.02798v3#S4.SS6)), Theorem 4.13, establish the following inequality conditional on Kahn–Saks monotonicity and ask whether it holds unconditionally.

Let $P=(X,\leq)$ be a finite poset, let $t\geq1$ be an integer, and let $\Omega(P,t)$ count weakly order-preserving maps $P\to[t]$. Write $b(x)=|\{y\in X:x\leq y\}|$ and let $r=|\max(P)|$. Then

$$
\boxed{\Omega(P,t)\geq t^r\prod_{x\notin\max(P)}
\left(\frac{t}{b(x)}+\frac12\right).}
$$

We prove this for **every finite poset and every positive integer parameter**, without assuming Kahn–Saks monotonicity. The result also appears as conditional Theorem 6.7 in Chan–Pak's later survey *Linear extensions of finite posets*, which again asks for an unconditional proof. The separate full Kahn–Saks conjecture is not resolved by this result.

## 1. The descent-moment lemma

Let $Q$ be a nonempty finite poset on $n$ elements. Choose a natural labelling $\lambda:X\to[n]$: an injective labelling increasing on comparable pairs. Such a labelling exists by taking any linear extension. For a linear extension $e=(e_1,\ldots,e_n)$, let $d(e)$ be the number of adjacent descents, i.e. positions where $\lambda(e_i)>\lambda(e_{i+1})$.

**Lemma 1.** If $E$ is the finite set of linear extensions of $Q$, then

$$
2\sum_{e\in E}d(e)\leq(n-1)|E|.
$$

**Proof.** A descent at a fixed adjacent position forces the two elements to be incomparable: the reverse relation is excluded by the linear extension, and the forward relation would contradict naturality of the labels. Swap the two adjacent incomparable elements. This gives a linear extension with an ascent at that position, and the same swap recovers the original extension. Consequently, the number of extensions with a descent at that position is at most the number with an ascent. Sum over all $n-1$ positions. $\square$

A weighted version follows. If $w(d)$ is nonnegative and nonincreasing on nonnegative integers, then

$$
2\sum_{e\in E}d(e)w(d(e))\leq(n-1)\sum_{e\in E}w(d(e)).\tag{1}
$$

To see this, put $a=\lfloor(n-1)/2\rfloor$. For every nonnegative integer $d$,

$$
(2d-(n-1))w(d)\leq(2d-(n-1))w(a).
$$

When $d\leq a$, the multiplier is nonpositive and $w(d)\geq w(a)$; when $d>a$, both comparisons reverse. Summing and applying Lemma 1 proves (1).

## 2. A lower bound for the smallest value of an order map

Let $M(Q,t)$ be the finite set of all weak order maps $Q\to[t]$. For $f\in M(Q,t)$ let $m(f)=\min_{x\in Q}f(x)$.

**Lemma 2.** If $n=|Q|\geq1$, then

$$
\frac{\sum_{f\in M(Q,t)}m(f)}{|M(Q,t)|}
\geq\frac{t}{n+1}+\frac12.\tag{2}
$$

**Proof.** Sort the elements by the pair $(f(x),\lambda(x))$ lexicographically. Naturality of the labels and monotonicity of $f$ imply that the sorted enumeration $e$ is a linear extension. Conversely, an increasing integer sequence

$$
1\leq u_1\leq u_2\leq\cdots\leq u_n\leq t
$$

realises $e$ as this unique sorted extension precisely when $u_i<u_{i+1}$ at every descent of $e$. Define gaps by

$$
g_0=u_1-1,\qquad
g_i=u_{i+1}-u_i-\mathbf{1}_{\lambda(e_i)>\lambda(e_{i+1})}
\quad(1\leq i<n),\qquad g_n=t-u_n.
$$

Each gap is a nonnegative integer, and $\sum_{i=0}^n g_i=t-1-d(e)$. Conversely such a gap vector determines the sequence by successive addition and hence the order map. The maps in both directions are inverses, with no valid vector when $t-1-d(e)<0$.

Let $w(d)$ count gap vectors of total $t-1-d$ with $n+1$ entries. This weight is nonincreasing in $d$: for $d_1\leq d_2$, adding $d_2-d_1$ to the first coordinate injects the vectors for $d_2$ into those for $d_1$. Coordinate permutation symmetry gives, for each descent count with valid vectors,

$$
\sum_g(g_0+1)=\frac{t+n-d}{n+1}\,w(d).
$$

Indeed, $\sum_{i=0}^n(g_i+1)=t+n-d$ in every vector, and all coordinates contribute equally to the sum over the set of vectors. The identity is also valid when the set is empty.

Summing over linear extensions, and using $m(f)=g_0+1$, we get

$$
\begin{aligned}
\frac{\sum_f m(f)}{|M(Q,t)|}
 &=\frac{t+n-\frac{\sum_e d(e)w(d(e))}{\sum_e w(d(e))}}{n+1}\\
 &\geq\frac{t+n-(n-1)/2}{n+1}\\
 &=\frac{t}{n+1}+\frac12
\end{aligned}
$$

by (1). The denominator is positive since constant maps always exist. $\square$

This is the step that removes the Kahn–Saks hypothesis. It may equivalently be written as

$$
\sum_{k=1}^t\Omega(Q,k)
 \geq\Omega(Q,t)\left(\frac{t}{n+1}+\frac12\right),
$$

because the maps whose minimum is at least $j$ are in bijection with maps into $[t-j+1]$ by subtracting $j-1$ from every label.

## 3. The upward-cone marginal and FKG

Let $x$ be a minimal element of $P$, put $R=P\setminus\{x\}$, and let $B=\{y\in R:x\leq y\}$. This is an upward-closed subset of $R$. For an order map $f$ on $R$, the number of possible values at $x$ is

$$
m_B(f)=|\{j\in[t]:j\leq f(y)\text{ for all }y\in B\}|.
$$

If $B=\varnothing$, then $m_B(f)=t$ and $\Omega(P,t)=t\Omega(R,t)$. Otherwise $m_B(f)=\min_{y\in B}f(y)$. Thus

$$
\Omega(P,t)=\sum_{f\in M(R,t)}m_B(f).\tag{3}
$$

For an order map $g\in M(B,t)$, let $W(g)$ count its extensions to a map on $R$. Given an outside map, every cross inequality has its lower endpoint outside $B$ and its upper endpoint in $B$, because $B$ is upward closed. Increasing the labels of $g$ therefore preserves every compatible outside map. We may also define $W$ on the full lattice of functions $B\to[t]$ by counting outside maps satisfying these cross inequalities even when $g$ is not monotone internally. It is nonnegative and increasing everywhere.

The finite lattice of all functions $B\to[t]$ is distributive. Its indicator of weak order maps is log-supermodular, since their set is closed under pointwise minimum and maximum. The function $g\mapsto m_B(g)$ is also increasing. Applying FKG to these two increasing functions and the indicator measure gives

$$
\left(\sum_{g\in M(B,t)}m_B(g)\right)
\left(\sum_{g\in M(B,t)}W(g)\right)
\leq |M(B,t)|\sum_{g\in M(B,t)}m_B(g)W(g).
$$

Restriction to $B$ and its complement is a bijection between maps on $R$ and pairs of compatible assignments. The second factor on the left is therefore $\Omega(R,t)$, and the final sum on the right is $\Omega(P,t)$ by (3).

When $B$ is nonempty, Lemma 2 with $n=|B|=b(x)-1$ implies

$$
\Omega(P,t)\geq
\left(\frac{t}{b(x)}+\frac12\right)\Omega(P\setminus\{x\},t).\tag{4}
$$

This local inequality is stronger than the source's earlier local bound $(t+1)/b(x)$ whenever $b(x)>2$.

## 4. Product induction

When $x$ is minimal, deleting $x$ does not change the upward cone size of any other vertex: if $y\leq x$ and $y\ne x$, minimality would fail. The surviving vertices' maximality is consequently unchanged as well. Repeatedly delete a minimal vertex, using (4) for $b(x)>1$ and the exact factor $t$ for $b(x)=1$. The empty poset has one order map, so multiplying the factors proves the displayed theorem. $\square$

The Lean result also covers the harmless $t=0$ boundary: for a nonempty finite poset the maximal-set factor is zero, while the empty poset contributes the empty product and the unique empty map.

## 5. Source alignment and verification

The Lean formalization counts actual weakly order-preserving maps of every finite partial order into Fin t, identified with $[t]$ by adding one. It verifies the gap bijection and weighted identities instead of assuming the order-polynomial expansion formula, and invokes Mathlib's established FKG theorem for an indicator of the actual finite map lattice. The supporting proof uses zero-extended maps on induced subsets, with a checked bijection to the exact subtype order maps, to make finite-set induction convenient.

The conditional source proof in §4.6 appears to reverse minimum and maximum in its unique-extremal-element discussion and contains a denominator typo in its Faulhaber sentence. Neither is used here. Our target is the unambiguous displayed inequality (4.16), with $b(x)$ defined in §2.

Targeted prior-art searches on December 2, 2026 included the exact authors, title, Theorem 4.13, formula (4.16), the later Chan–Pak survey, and unconditional sharpened Björner–Wachs order-polynomial bounds. No earlier unconditional proof was identified. This is a search result, not a guarantee of priority or a claim of human peer review.

We credit Chan, Pak and Panova for posing the question and developing the earlier correlation method, and FKG for the established correlation inequality. The new argument is the unconditional descent moment and gap-average estimate, together with the direct upward-cone marginal.
