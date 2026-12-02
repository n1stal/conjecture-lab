# Nonexistence of the proposed sumset multiplicity limit

**Jaime Nistal, with OpenAI Codex assistance.**

## Source and statement

Saad A. Awan, Steven J. Miller, Linh Nguyen, Steven Senger and Elvis Wong,
[*Gaps in the Most Frequent Sizes of Integer Sumsets*](https://arxiv.org/html/2611.07303v1),
arXiv:2611.07303v1, Section 5.2, Question 4, ask about the asymptotics of the
multiplicity count from Proposition 5.7. Their parameter $q$ ranges over the positive integers;
$h\ge2$ and $k\ge3$ are fixed, and $\sigma\in(0,h+1)$.
In their notation, $\nu_q(s)$ counts the pairs consisting of a
$k$-element subset $A$ of $\{1,\ldots,q\}$ and a nonnegative integer
coefficient vector of sum $h+1$, with dot product $s$ against the increasing
enumeration of $A$. They ask if the limit

$$
q^{-(k-1)}\nu_q(\lfloor \sigma q\rfloor)
$$

exists for every $\sigma\in(0,h+1)$.

The answer to that universal question is **no**, already for $h=2$,
$k=3$, $\sigma=1$. We prove two conflicting subsequence estimates:

$$
\frac{\nu_{6t}(6t)}{(6t)^2}\ge \frac34\quad(t\ge5),
\qquad
\frac{\nu_q(q)}{q^2}\le \frac23\quad(q\ge2,\ 3\nmid q).
$$

This is a disproof of the universal limit assertion, not a finite test
of the function, nor a claim to answer every other question in Section 5.2.

## Counting model

For $h=2,k=3$, a coefficient vector is equivalently a multiset $M$
of three elements of $A$: each element of $A$ occurs with its specified
multiplicity. In the reverse direction, count the occurrences of each
element of $A$ in $M$. This is a bijection, including when some
coefficients are zero. Consequently, $\nu_q(q)$ counts all pairs
$(A,M)$ with $|A|=3,\ A\subseteq[1,q]$, $M$ having total cardinality
three and support contained in $A$, and $\sum M=q$.

There are three mutually exclusive multiplicity types, according to
whether the support of $M$ has size one, two or three.

### Type one

The only possible multiset with support size one is
$M=\{q/3,q/3,q/3\}$, when $3\mid q$ and $q\ge3$. Exactly
$\binom{q-1}{2}$ subsets $A$ contain its support. No pair of this type
exists if $3\nmid q$.

### Type two

Write $M=\{x,y,y\}$ with $x\ne y$. The multiplicity-two element $y$
uniquely identifies the multiplicity pattern. The sum condition gives
$x=q-2y$. Thus precisely the following parameters are possible:

$$
1\le y\le \left\lfloor\frac{q-1}{2}\right\rfloor,
\qquad y\ne q-2y.
$$

For each such $y$, any third element $z\in [1,q]\setminus\{x,y\}$
specifies one pair $(\{x,y,z\},\{x,y,y\})$. Distinct parameters give
distinct pairs: recover $y$ from the multiplicity-two element, then
$x=q-2y$ and $z$ as the element outside the support. Hence their number is

$$
(q-2)\#\left\{y\in\mathbb Z:1\le y\le\lfloor(q-1)/2\rfloor,\ y\ne q-2y\right\}.
$$

For $q=6t,\ t\ge1$, the set of possible $y$ is
$[1,3t-1]\setminus\{2t\}$, of size $3t-2$.
For arbitrary $q\ge2$, its cardinality is at most $(q-1)/2$.

### Type three

If all three elements of $M$ are distinct, write them as $a<b<c$.
They determine $A=\{a,b,c\}$ and satisfy $a+b+c=q$. In particular
$1\le a\le q/3$, $1\le b\le q/2$, and $c=q-a-b$. Thus
there are at most $\lfloor q/3\rfloor\lfloor q/2\rfloor$ such
pairs. This rectangular bound need not be exact.

## Contradictory bounds

For $q=6t$, types one and two are disjoint and give

$$
\begin{aligned}
\nu_{6t}(6t)&\ge \binom{6t-1}{2}+(3t-2)(6t-2)\\
&=36t^2-27t+5\\
&\ge27t^2=\tfrac34(6t)^2\qquad(t\ge5).
\end{aligned}
$$

The last inequality follows from $9t^2-27t+5\ge0$ for $t\ge5$.

For $q\ge2$ not divisible by three, types two and three exhaust the count.
We therefore have

$$
\begin{aligned}
\nu_q(q)&\le \left\lfloor\frac{q-1}{2}\right\rfloor(q-2)
  +\left\lfloor\frac q3\right\rfloor\left\lfloor\frac q2\right\rfloor\\
&\le\frac12q^2+\frac16q^2=\tfrac23q^2.
\end{aligned}
$$

If the proposed normalized sequence had a real limit $L$, convergence
with tolerance $1/100$ would force both $L>3/4-1/100$ and
$L<2/3+1/100$, an impossibility. Both subsequences are unbounded, so this
is an asymptotic separation rather than a calculation at finitely many $q$.

## Formal verification

- **AwanDefs.lean** defines the source coefficient-vector count
  (source q) for the counterexample parameters. A vector is indexed by
  the subtype of elements of the three-element subset $A$, rather than
  by their increasing-enumeration positions; these are canonically
  in bijection. Every coefficient belongs to Fin 4 since the
  nonnegative coefficients sum to three.
- **AwanCounting.lean** proves the combinatorial lower and upper bounds
  for actual finite sets of multiset configurations, including
  injectivity of the type-one and type-two parameterizations, their
  disjointness, and the exhaustive type-two/type-three covering when
  $3\nmid q$.
- **Solution.lean** proves the exact cardinality equivalence of the
  source count and the multiset count by an explicit multiplicity
  expansion and inverse, then derives the topological nonconvergence
  theorem Awan.question4_no_limit.

The proof uses no custom axioms, no sorry, and no native-decide as a
trusted computation. The selected theorem depends only on propext,
Classical.choice, and Quot.sound. Challenge.lean contains the identical
selected theorem with an intentional statement-only placeholder for
comparator verification.

## Attribution and scope

The multiplicity function, its source setting and the question belong
to the five authors named above. The arithmetic nonconvergence
argument and its formalization were developed in this project.
The checked theorem negates existence of the proposed pointwise limit
at a single valid parameter triple, which suffices to answer the
universal limit question negatively. It does not assert a complete
classification of the resulting residue-dependent distributions or
resolve the separate Questions 1–3.
