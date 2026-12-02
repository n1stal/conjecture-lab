# No fixed initial segment determines the face vector of a connected matroid base polytope

**Jaime Nistal, with Codex/AI assistance.**

## Original problem and exact answer

Luis Ferroni and Benjamin Schröter, *Face enumeration for split matroid polytopes*,
[arXiv:2310.05487v2, §3.2, Problem 3.5](https://arxiv.org/html/2310.05487v2#S3.SS2),
ask whether a universal constant $c$ exists such that the counts of faces of
dimensions $0,\ldots,c-1$ determine the entire face vector of a matroid base
polytope. They also raise variants with size and rank provided, or with the
matroids connected. Their published finite examples show that four entries do
not suffice for connected rank-four matroids on nine elements.

**Theorem.** For every nonnegative integer $c$, there are connected matroids
$M,N$ with equal ground-set cardinality and equal rank, whose base polytopes
have equal numbers of all faces of dimensions less than $c$, but different
complete face vectors. In particular, no universal $c$ exists, even with
both rank and ground size supplied as additional information.

This is not a finite-case computation or a claim about the different
simplicial-complex or Whitney-number notions of a matroid's face vector. No
claim is made about Question 3.4 on log-concavity, or about the restricted
sparse-paving variant (for which the source itself supplies a positive result).

## 1. The matroid and its geometric faces

Let $s\ge2$ and let $a_1,\ldots,a_s\ge1$ be integers. Partition the ground set
into nonempty classes $E_i$ of size $a_i$. Take the truncation to rank $s-1$
of the partition matroid allowing at most one element per class. A basis
consists of one element from each class except one omitted class. All ground
elements occur in bases. The rank is $s-1$.

Any two distinct elements $e,f$ can be exchanged in a basis. When they
belong to the same class, take a basis containing $e$ and omit an arbitrary
different class; replacing $e$ by $f$ leaves a basis. When they belong to
different classes, take a basis containing $e$, omitting the class of $f$;
the replacement changes only the omitted class. Hence each pair belongs
to a common fundamental circuit, proving connectedness.

Writing $x(E_i)=\sum_{e\in E_i}x_e$, its base polytope is exactly

$$
 Q=\{x\in\mathbb{R}^{E}: x_e\ge0,\ x(E_i)\le1\ (\forall i),\
                    \sum_i x(E_i)=s-1\}.
$$

Every basis indicator lies in this convex set. Conversely, for $x\in Q$
the numbers $d_i=1-x(E_i)$ are nonnegative and sum to one. Choose the
omitted class $i$ with probability $d_i$. Independently sample one element
in each remaining class $j$ with probabilities $x_e/x(E_j)$ when $x(E_j)>0$,
and any probability distribution otherwise. The expected indicator of this
basis at element $e\in E_j$ is $x_e$: class $j$ is retained with probability
$1-d_j=x(E_j)$. Thus $x$ is a convex combination of basis indicators.
This argument is formalized using a finite sum of nonnegative weights,
including the zero-mass case.

Each nonempty face of $Q$ is determined by which coordinate inequalities
and class-sum inequalities are tight throughout the face. Given a nonempty
exposed face, choose a point in it where every inequality not tight throughout
is strict, by averaging finitely many witnesses. If another point satisfies
all the active equalities there, a sufficiently small step in the opposite
direction from the averaged point stays in $Q$. The maximum of the exposing
functional forces the other point into the face. Conversely, each active set
at a point exposes a face by summing the active linear functionals. All faces
of a finite polytope are exposed.

A face therefore corresponds to a nonempty set $T\subseteq[s]$ of classes
allowed to be unsaturated, and sets $S_i\subseteq E_i$ of allowed support
coordinates. One has:

- If $T=\{o\}$, then $S_o=\varnothing$ and every other $S_i$ is nonempty.
- If $|T|\ge2$, all $S_i$ are nonempty.

Indeed the deficits are nonnegative and sum to one. A zero class mass forces
all deficit into that one class, and a single unsaturated class necessarily
has zero mass. Conversely each listed descriptor is realized by a point
with mass $1-1/|T|$ on classes in $T$ and mass $1$ on the other classes,
distributed uniformly over its prescribed nonempty supports (zero on the
empty one). At this point precisely the prescribed constraints are tight.
Distinct descriptors give distinct faces.

The affine dimension is the number of allowed support coordinates minus the
rank of its active sum equations. When $T=\{o\}$, there is one equation for
each of the $s-1$ nonempty support classes, and the total-sum equation is
redundant:

$$\dim F=\sum_{i\ne o}(|S_i|-1).$$

When $|T|\ge2$, there is one equation for every tight class outside $T$, and
one for the union of all classes in $T$:

$$\dim F=\sum_i(|S_i|-1)+|T|-1.$$

The equations are independent because they sum disjoint nonempty coordinate
blocks. More explicitly, the affine-span direction is the subspace defined
by homogeneous active equalities, as the small-step argument gives both
inclusions. Restriction to allowed coordinates identifies it with the kernel
of the map taking one sum per nonempty block. This map is surjective by
choosing one representative coordinate in every block. Rank-nullity proves
the displayed dimensions. This also proves that $Q$ itself has dimension
$|E|-1$.

## 2. Face enumerator

For a positive integer $a$ define

$$
 P_a(X)=\sum_{k=0}^{a-1}\binom{a}{k+1}X^k
        =\frac{(1+X)^a-1}{X}.
$$

The polynomial counts the nonempty subsets of a class according to size
minus one. Put $V=\prod_{i=1}^sP_{a_i}$ and
$C_s=P_s-s=\sum_{r=2}^s\binom{s}{r}X^{r-1}$.
The classification and dimensions above give the complete face-generating
polynomial

$$
 F(X)=V(X)C_s(X)+\sum_{o=1}^s\prod_{i\ne o}P_{a_i}(X).
 \tag{1}
$$

The singleton choices for $T$ give the second term; the other choices give
the first. In the Lean formalization these are actual counts of the subtype
of nonempty exposed subsets of the real convex hull of basis indicators,
with the requested affine dimension; no face formula is assumed.

## 3. Arbitrarily long identical prefixes

Fix $c\ge0$ and put $L=2c+4$. Use the distinct class lengths
$a_i=2^{i+1}$, $0\le i<L$, with positive integer multiplicities $m_i$.
Write $s=\sum_i m_i$, $V_m=\prod_iP_{a_i}^{m_i}$ and (1) as

$$
 F_m=V_m(C_s+R_m),\qquad R_m=\sum_i m_i/P_{a_i}.
 \tag{2}
$$

The division takes place in $\mathbb Q[[X]]$, since $P_a(0)=a>0$; the
product is the polynomial (1).

Consider the linear map on $\mathbb Q^L$ with the following $3+2c=L-1$
coordinates:

$$
 \sum_i u_i,\quad \sum_i(i+1)u_i,\quad \sum_i a_i u_i,\quad
 [X^k]\sum_i u_i P'_{a_i}/P_{a_i},\quad
 [X^k]\sum_i u_i/P_{a_i}\quad(0\le k<c).
$$

Its kernel contains a nonzero rational vector, by rank-nullity. Clearing
denominators gives a nonzero integer kernel vector $u$. Use
$m_i=1+\max(u_i,0)$ and $n_i=1+\max(-u_i,0)$. These are distinct positive
integer vectors and $m_i-n_i=u_i$.

The first and third constraints give equal number of classes $s$ and equal
ground cardinality. The second gives
$V_m(0)=\prod_i2^{(i+1)m_i}=V_n(0)$.
The logarithmic derivatives $V'_m/V_m=\sum_i m_i P'_{a_i}/P_{a_i}$ and
$V'_n/V_n$ agree in degrees less than $c$. Comparing coefficients of
$V'=V(V'/V)$ successively, in characteristic zero, shows equality of the
coefficients of $V_m,V_n$ up to at least degree $c-1$. In fact the recurrence
determines the next coefficient as well. The last constraints make $R_m,R_n$
agree in degrees less than $c$. Since $s$ is the same, (2) proves
$[X^k]F_m=[X^k]F_n$ for every $k<c$. This includes the vacuous prefix at $c=0$.

## 4. The full face enumerators are different

It remains essential to prove that the linear collision did not merely
produce two descriptions of the same complete face vector.

Substitute $y=1+X$. Let

$$
 U_m(y)=\prod_i(1-y^{a_i})^{m_i},\qquad
 T_m(y)=\sum_i\frac{m_i y^{a_i}}{1-y^{a_i}}.
$$

Then the polynomial identity (viewed also in the formal series ring)

$$
 (1-y)^s F_m(y-1)=
 U_m(y)\Big(\sum_{j=0}^{s-1}y^j-sy+(1-y)T_m(y)\Big)
 \tag{3}
$$

follows from (2), since $P_a(y-1)=(1-y^a)/(1-y)$ and
$\sum_i m_i/(1-y^{a_i})=s+T_m(y)$.

Let $k$ be the first index where $m_k\ne n_k$. Set $a=a_k$ and
$d=m_k-n_k\ne0$. The lengths are even and separated by at least two.
Modulo $y^{a+2}$, terms from larger indices vanish, and terms of degree
$2a$ or above vanish because $a\ge2$. Define common lower-index expressions

$$
 U=\prod_{i<k}(1-y^{a_i})^{m_i},\quad
 T=\sum_{i<k}\frac{m_i y^{a_i}}{1-y^{a_i}},\quad
 B=\sum_{j<s}y^j-sy+(1-y)T.
$$

Thus the difference of the right-hand sides of (3), modulo $y^{a+2}$, is

$$
\begin{aligned}
 &U(1-m_k y^a)(B+(1-y)m_k y^a)\\
 &\quad-U(1-n_k y^a)(B+(1-y)n_k y^a)\\
 &=d y^a U(1-y-B).
\end{aligned}
$$

Here $U(0)=1$, $[y^1]U=0$, $B(0)=1$, and $[y^1]B=1-s$. The coefficient
of $y^{a+1}$ in this difference is $d(s-2)$, nonzero: all multiplicities are
positive and $s\ge L\ge4$. Consequently the formal series, and hence the
original polynomials $F_m,F_n$, differ.

The exact coefficient inequality is proved in Lean using truncated jets
and the same substitution, not a contingent numerical search.

## 5. Conclusion and verification

Applying Section 1 to the multiplicity vectors from Section 3 gives
connected matroids of equal rank $s-1$ and equal ground size with all
required initial face counts equal. Section 4 proves their full enumerators
differ. Since the whole polytope has dimension one less than its ground
size, the two face vectors have the same length. This answers Problem 3.5
negatively in its stronger variant with rank and size both known and
connected matroids.

All lemmas, including the actual matroid axioms, basis hull, exposed-face
classification, rank-nullity dimension formula, counting, and
characteristic-zero linear collision, were formally checked with Lean 4.36.0
and pinned Mathlib. The selected theorem FSPrefix.ferroni_schroeter_no_prefix
uses only propext, Classical.choice, and Quot.sound. The challenge declaration
matches the fully elaborated solution declaration. An independent AI replay
of the solution passed. No human peer review or author endorsement is claimed.

Prior-art note: Ferroni and Schröter's original finite examples and
sparse-paving positive result are credited above. Partition matroids,
truncation, dimension/rank-nullity, generating functions, and formal power
series are classical. Targeted literature searches for the exact Problem
3.5, arbitrary initial face-number prefixes, and the connected same-rank/
same-size variant did not locate a previous full resolution as of 2026-12-02.
Novelty is claimed for the general negative answer, not for standard
ingredients or previously published finite examples.
