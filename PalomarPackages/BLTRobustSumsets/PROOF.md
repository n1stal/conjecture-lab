# A counterexample to Bollobás–Leader–Tiba's linear robust sumset question

## 1. Exact question and result

For finite sets of integers $A,B$, each of cardinality $n>0$, put

$$
 S(A,B)=\min\{|X+Y|:X\subseteq A,\,Y\subseteq B,\,2|X|\ge n,\,2|Y|\ge n\}.
$$

Published Question 7 of Bollobás–Leader–Tiba, *Large sumsets from small subsets*, Israel J. Math. 268 (2025), p.305, asks whether there exists an absolute real constant $c>0$ such that some $C\subseteq B$ always satisfies

$$
 |C|\le cS(A,B)/n,\qquad |A+C|\ge S(A,B).
$$

**The answer is no.** We prove the following stronger quantitative claim.
For each integer $k\ge0$, there is a finite set of integers $A$ with
$n=2^{12k}$, writing $s=S(A,A)$,

$$
 3^{12k}/6\le s\le3^{12k},
$$

such that every $C\subseteq A$ with $|A+C|\ge s$ satisfies

$$
 \boxed{\quad |C|n\ge ((7/6)^k-6)s.\quad}
$$

Thus the ratio $|C|/(s/n)$ is unbounded for any successful translate set; in fact this lower bound grows as a positive power of $n$.

## 2. The ternary encoding

For $d=12k$, let $D_d=\{0,1\}^d$ and

$$
 A_d=\left\{\sum_{i=0}^{d-1}x_i3^i:x\in D_d\right\}.
$$

Radix-3 encoding is injective both on binary and ternary words (successively compare residues modulo 3, then divide by 3). It has no carry on sums of binary words: the digit of the sum at coordinate $i$ is exactly $x_i+y_i\in\{0,1,2\}$.

Consequently $A_d$ has $2^d$ elements, and $A_d+A_d$ has $3^d$ elements. Every subset $X\subseteq A_d$ corresponds bijectively to a subset of binary words, and the cardinality of $X+Y$ is precisely the cardinality of the set of coordinatewise ternary word sums. It remains to prove the robust lower bound for arbitrary halves and a uniform upper bound for sampled translates.

## 3. A robust lower bound from a six-symbol coupling

Let $U,V$ be random binary words, sampled independently across positions, with each coordinate pair distributed as

| pair | probability |
|---|---:|
| (0,0) | 1/3 |
| (0,1) | 1/6 |
| (1,0) | 1/6 |
| (1,1) | 1/3 |

The marginal laws of $U,V$ are uniform on $D_d$, and the word $U+V$ is uniform on the $3^d$ ternary words. These distributions can be generated exactly by independent uniform six-symbol coordinates (two copies each of the equal pairs, one each of the unequal pairs).

We need the following elementary correlation estimate, proved here so no noise-operator theorem is assumed. For real functions $f,g:D_d\to\mathbb R$, write $E_d$ for uniform expectation, $J_d(f,g)=\mathbb E[f(U)g(V)]$, and $V_d(f)=E_d(f^2)-(E_df)^2$. Then

$$
 J_d(f,g)\ge(E_df)(E_dg)-\frac{V_d(f)+V_d(g)}6. \tag{1}
$$

At $d=0$ there is one word and equality holds. To induct, split the first bit and write

$$
 f_+(x)=\frac{f(0x)+f(1x)}2,\qquad
 f_-(x)=\frac{f(0x)-f(1x)}2
$$

(and analogously $g_+,g_-$). The displayed pair law gives, by direct expansion,

$$
 J_{d+1}(f,g)=J_d(f_+,g_+)+\tfrac13J_d(f_-,g_-).
$$

Also $E_{d+1}f=E_df_+$ and
$V_{d+1}(f)=V_d(f_+)+E_d(f_-^2)$.
By $(a+b)^2\ge0$ and the uniform marginals,

$$
 J_d(f_-,g_-)\ge-\tfrac12(E_df_-^2+E_dg_-^2).
$$

Combine this with the induction hypothesis for $f_+,g_+$ to obtain (1) in dimension $d+1$.

Now take $f,g$ to be indicators of subsets of $D_d$ with at least half its elements. Their means are at least $1/2$, and each variance is at most $1/4$, since $u-u^2\le1/4$. Equation (1) yields

$$
 \Pr(U\in X,V\in Y)\ge \tfrac14-\tfrac{1}{6}(\tfrac14+\tfrac14)=\tfrac16.
$$

The event on the left implies $U+V\in X+Y$, and $U+V$ is uniform ternary. Therefore every two halves have sumset size at least $3^d/6$. The integer embedding proves

$$
 3^d/6\le S(A_d,A_d)\le3^d. \tag{2}
$$

## 4. Exponentially small tails for sampled translates

Put $d=12k$, and call a ternary word **high** if it contains at least $5k$ digits equal to 1. For $\lambda=4/3$, the finite product identity

$$
 \sum_{w\in\{0,1,2\}^d}\lambda^{\#\{i:w_i=1\}}=(2+\lambda)^d
$$

implies

$$
 |\text{high}|(4/3)^{5k}\le(10/3)^{12k}.
$$

After division the ratio to $3^{12k}$ is bounded by

$$
 \left(\frac{(10/9)^{12}}{(4/3)^5}\right)^k
 =\left(\frac{976562500}{1162261467}\right)^k
 \le (6/7)^k. \tag{3}
$$

For any fixed binary word $v$, the number of ones in $x+v$ is the Hamming distance between $x$ and $v$. Call $x$ **low for $v$** if that distance is less than $5k$. This time use $\lambda=3/4$; since $0<\lambda<1$, a low word contributes at least $(3/4)^{5k}$ to the following product sum:

$$
 \sum_{x\in D_d}\lambda^{\mathrm{dist}(x,v)}=(1+\lambda)^d.
$$

Thus

$$
 |\text{low for }v|(3/4)^{5k}\le(7/4)^{12k}.
$$

The ratio to $2^{12k}$ is bounded by

$$
 \left(\frac{(7/8)^{12}}{(3/4)^5}\right)^k
 =\left(\frac{13841287201}{16307453952}\right)^k
 \le(6/7)^k. \tag{4}
$$

Both rational comparisons are exact; all product identities are finite distributivity, not probabilistic approximations.

For any translate set $C\subseteq A_d$, every point of $A_d+C$ has a ternary word representation; either it is high, or it belongs to the image of the low words for one of the chosen translate words. A union bound on cardinalities using (3) and (4) gives

$$
 |A_d+C|\le (6/7)^k\big(3^d+|C|2^d\big). \tag{5}
$$

## 5. Contradiction to the universal constant

Let $s=S(A_d,A_d)$. If $|A_d+C|\ge s$, then (2), (5), and $n=2^d$ imply

$$
 s\le (6/7)^k(6s+|C|n).
$$

Rearranging proves the boxed inequality in Section 1. If a universal constant $c>0$ existed, choose an integer $k$ with $(7/6)^k>c+6$; for example the elementary Bernoulli lower bound $(7/6)^k\ge1+k/6$ ensures such $k$. Then the proposed bound $|C|n\le cs$ contradicts the boxed inequality, since $s>0$.

The construction uses **actual finite integer sets** and arbitrarily large dimensions, not modular groups or numerical case checking. It refutes the full quantifier over absolute constants. More quantitatively, the growing factor can be written $n^{\log_2(7/6)/12}-6$, a positive power of $n$.

## 6. Independent alternative tail estimate

For reference the supplied optional checked modules also give a direct Chebyshev estimate for any $d>0$: the number of ones in a uniformly sampled ternary word has mean $d/3$ and variance $2d/9$. For a fixed binary translate, the number of mismatches in a uniform binary word has mean $d/2$ and variance $d/4$. Splitting at $5d/12$, the high and low tails have fractions at most $32/d$ and $36/d$, respectively. Thus

$$
 |A_d+C|\le 3^d(32/d)+|C|2^d(36/d).
$$

This alone suffices to refute the linear sampling bound; the main proof uses the stronger exponential estimate.

## 7. Lean correspondence and verification

- Means.lean: literal finite sums and cardinality of word spaces.
- Coupling.lean: exact six-symbol law, all marginals including the ternary sum, and conditional recursion.
- Noise.lean: inequality (1) by induction.
- RobustLower.lean: arbitrary-half lower bound.
- Radix.lean: injective radix encoding of actual integer sets, no carries and cardinality transport.
- RobustMinimum.lean: the source minimum, attained over all eligible subsets.
- ExpMoments.lean, ExpUpper.lean: exact product moments, both exponential tails, and (5).
- CountMoments.lean, CountTail.lean, UpperBits.lean: optional independent elementary Chebyshev route.
- Solution.lean: exact full source disproof and the stronger quantitative theorem.

The selected statements are RobustSumset.blt_question7_false and
RobustSumset.blt_question7_quantitative. All assumptions and subset quantifiers are in the literal source model. Lean reports only the standard axioms propext, Classical.choice, and Quot.sound for both. No custom axioms, unproved lemmas, native decision procedure, or numerical estimates are used. The separate canonical Challenge contains the two intentional theorem placeholders for comparison; they are **not** used in Solution. See PRIOR_ART.md for exact source and earlier results.
