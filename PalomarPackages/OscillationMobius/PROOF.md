# A closed formula for the principal Möbius function of increasing oscillations

Jaime Nistal, with OpenAI Codex (AI-assisted mathematical research)

## 1. Statement

Robert Brignall and David Marchant studied principal Möbius values of increasing oscillations in their 2018 paper [The Möbius function of permutations with an indecomposable lower bound](https://arxiv.org/abs/1710.03122v2), particularly the recursion of Theorem 19 and banding Conjecture 21 in Section 5. The arithmetic connection discussed there and in [Marchant's thesis, Chapter 4, p. 62](https://oro.open.ac.uk/70775/1/Thesis.pdf#page=77) can be made explicit.

Write $m(\pi)=\mu(1,\pi)$ for the principal Möbius function of ordinary permutation patterns, and $\mu_a$ for the arithmetic Möbius function. Let

$$
J_2(r)=\sum_{d\mid r}\mu_a(r/d)d^2,\qquad
C_c(r)=\sum_{\substack{d\mid r\\ d\equiv c\pmod3}}\mu_a(r/d).
$$

Here $J_2$ is Jordan's second totient and $\varphi$ is Euler's totient. We prove

$$
\boxed{-m(W_{2r-2})=J_2(r)-2\varphi(r)+C_1(r)\quad(r\ge3),}
$$
$$
\boxed{m(W_{2r-1})=J_2(r)-\varphi(r)-C_2(r)\quad(r\ge2).}
$$

The two increasing-oscillation phases have equal principal Möbius values. Together with $m(W_1)=1$ and $m(W_2)=-1$, the formulas determine every length. We also disprove the original global banding statement both literally and with the natural half-length normalization.

## 2. The exact path-pattern model

Use path indices $0,\dots,N-1$. For $p\in\{0,1\}$, let $K_p$ be the permutation of these indices which swaps each disjoint adjacent pair $i,i+1$ for which $i\equiv p\pmod2$, leaving unpaired endpoints fixed. The permutation obtained by interpreting $K_p$ as position ranks and $K_{1-p}$ as value ranks has ordinary rank-list entries $K_{1-p}(K_p(i))$. This is the increasing oscillation with phase $p$: phase zero begins with a descent and equals $W_N$; phase one is its inverse. For instance, in one-based notation the first phase-zero examples of lengths 4, 5 and 6 are $3142,31524,315264$, as in the source.

Each $K_p$ is an involution. Two nonadjacent path indices are in their natural order in both rank orders; adjacent path indices are reversed in exactly one order. Consequently a selected subset of path vertices has inversion components equal to its maximal contiguous selected runs. In the ordinary permutation these runs occur in direct-sum order. A run of length $s\ge3$ starting at path index $i$ has phase $p+i\pmod2$; length 1 and length 2 have just one shape each. Gaps between runs must contain at least one unselected point. This also follows by deleting one path vertex at a time: deleting index $i$ splits the path into lengths $i$ and $N-i-1$, whose phases are $p$ and $p+i+1\pmod2$. Compressing each of the two rank orders produces precisely the direct sum of those two pieces.

The decomposition is unique. Within a run of length $s$, every nontrivial initial segment of positions has a value which is at least the length of that segment (in zero-based ranks), so no internal direct-sum cut is possible. The two phases for $s\ge3$ are distinct: their first ranks are 2 and 1. Hence ordinary patterns of oscillations correspond bijectively to words of canonical path blocks, each specified by its length and, when the length is at least three, its phase.

This characterization is proved through explicit rank-list deletion in Lean. In particular, the proof does not assume a shape-embedding table or count embeddings with multiplicity. It counts **distinct normalized permutations**.

For an arbitrary word of such blocks, every lower pattern splits as a concatenation of lower words in the host blocks. Conversely, combining distinct lower words in each host block produces a lower pattern. This is because normalized deletion respects direct sum, and it can be performed separately in each summand.

Flipping every phase preserves this order and the total size of a word, and is an involutive bijection of lower patterns. Applying the defining Möbius recursion under this bijection (inductively on size) proves that the two oscillation phases have equal principal Möbius values.

## 3. Repeated-family cancellation

For a nontrivial canonical block $\alpha$, an integer $r\ge1$ and flags $l,t\in\{0,1\}$, let $F(\alpha,r,l,t)$ be the direct sum of $r$ copies of $\alpha$, with a singleton at the beginning if $l=1$ and a singleton at the end if $t=1$. The candidate Möbius weight of this word is
$$
(-1)^{l+t}m(\alpha).
$$
Assign 1 to the singleton and -1 to the two-singleton word $12$; assign zero to all other words (including the empty word). The families indexed by nontrivial blocks, positive repetition counts, and endpoint flags have distinct words. This agrees with the known decomposable-permutation structure in Burstein–Jelínek–Jelínková–Steingrímsson (2011) and the families used by Brignall–Marchant. We give an independent cancellation proof for these path words.

Fix a host word $H$ and one nontrivial block $\alpha$. Let $C_{lt}$ be the maximum positive number of copies that fit with flags $l,t$, or zero if no positive number fits. Since deleting a whole copy preserves admissibility, the number of positive repetition counts that fit is $C_{lt}$.

Suppose $H=A\oplus B$, with both host words nonempty. A lower family can be split across the two words into $i$ and $j$ copies, $i+j=r$, with the leading singleton assigned to $A$ and trailing singleton to $B$. Indeed, if the original lower word meets both host words, this is just its split into a prefix and a suffix. If all of it was in $B$, put the initial singleton (if requested) in $A$ and delete its original occurrence in $B$; any nonempty host contains a singleton. The case where all of the lower word is in $A$ is analogous. Thus the maximum is additive:
$$
C_{lt}(A\oplus B)=C_{l0}(A)+C_{0t}(B).
$$
With at most one requested singleton, a repetition count of zero is always admissible in a nonempty host, so this formula is valid even when one of the capacities is zero. It follows that
$$
C_{00}(H)-C_{10}(H)-C_{01}(H)+C_{11}(H)=0.
$$
The singleton and increasing pair also both occur in a decomposable nonempty host with at least two blocks, with weights cancelling.

Consequently the candidate weights have zero total over every decomposable upper word. For a single indecomposable block they agree with its actual Möbius weight by construction; for the singleton they equal 1. Induction on the size of a decomposable upper word now proves agreement everywhere: all proper lower weights equal the actual weights by induction, and both the candidate and true Möbius zeta sums vanish. For the empty permutation the extension of the principal value is zero. This proves the repeated-family identity for all lower patterns of oscillations.

## 4. Exact packing costs in an indecomposable host

Fix a phase-zero path of length $N\ge4$. For a nontrivial block $\alpha=(L,p)$, define the initial slack $s$ and the repeat stride $d$ as follows:

- $L=2$: $s=0,d=3$.
- $L\ge3$: $s=p$; $d=L+1$ for odd $L$, and $d=L+2$ for even $L$.

Indeed, the first copy starts at the earliest path vertex of matching parity (no parity restriction for length two). After one run, leave one unused vertex; if its next permissible start has wrong phase, leave one more unused vertex. This greedy choice is optimal: choosing a later start cannot improve the space available to later runs.

The exact number of points needed for a family with $r\ge1$ copies and endpoint flags $l,t$ is
$$
s+(r-1)d+L+2(l+t).
$$
An initial singleton occupies one vertex, followed by a gap, so shifts the optimal start by two and preserves its parity. A terminal singleton likewise costs two vertices. It follows that the capacity is
$$
C_{lt}=\left\lfloor\frac{N+d-L-s-2(l+t)}{d}\right\rfloor
$$
when the numerator is nonnegative, with zero capacity otherwise.

Write $I_a(k)=[a\mid k]$. Our host lengths will be $N=2m$ or $2m+1$, with $m\ge2$. For length $2a-2\ge4$, the two phases have $d=2a$, and for length $2a-1\ge3$, both also have $d=2a$. Combining the two phase-specific coefficients $C_{00}-C_{10}-C_{01}+C_{11}$ gives:

| Host length | Block length $2a-2$, $a\ge3$ | Block length $2a-1$, $a\ge2$ |
|---|---|---|
| $2m$ | $I_a(m+1)-I_a(m-1)$ | $2(I_a(m)-I_a(m-1))$ |
| $2m+1$ | $2(I_a(m+1)-I_a(m))$ | $I_a(m+1)-I_a(m-1)$ |

For example, for an even host and even block the combined coefficient is
$$
\lfloor (m+1)/a\rfloor-\lfloor m/a\rfloor
-\lfloor (m-1)/a\rfloor+\lfloor(m-2)/a\rfloor,
$$
which equals $I_a(m+1)-I_a(m-1)$. The other cases use the same identity
$\lfloor k/a\rfloor-\lfloor(k-1)/a\rfloor=[a\mid k]$.
These computations include the two phases even when the block is too large to fit; its capacity is then zero automatically.

The single block $21$ has stride three, so its coefficient is
$$
c(N)=\lfloor (N+1)/3\rfloor-2\lfloor (N-1)/3\rfloor+\lfloor (N-3)/3\rfloor
=\begin{cases}1&N\equiv0\pmod3,\\-1&N\equiv1\pmod3,\\0&N\equiv2\pmod3.\end{cases}
$$
Its Möbius weight is -1.

## 5. Divisor-sum recurrence

Define
$$
E(r)=-m(W_{2r-2})\quad(r\ge3),\qquad
O(r)=m(W_{2r-1})\quad(r\ge2),
$$
and extend by $E$1$=E(2)=O$1$=0$. Put
$$
A(r)=\sum_{a\mid r} E(a),\qquad B(r)=\sum_{a\mid r}O(a).
$$

For a host of either parity and length at least four, both $1$ and $12$ occur, so their contributions cancel. All remaining Möbius values are precisely the repeated-family weights of Section 3. Including the upper permutation itself, the sum is zero by the defining Möbius identity. Substitute the table in Section 4, noting the minus sign in the definition of $E$. The even host gives
$$
0=-c(2m)-A(m+1)+A(m-1)+2B(m)-2B(m-1).
$$
The odd host gives
$$
0=-c(2m+1)-2A(m+1)+2A(m)+B(m+1)-B(m-1).
$$
Equivalently,
$$
\begin{aligned}
A(m+1)&=A(m-1)+2(B(m)-B(m-1))-c(2m),\\
B(m+1)&=B(m-1)+2(A(m+1)-A(m))+c(2m+1).
\end{aligned}
$$
The starting values are $A$1$=A(2)=B$1$=0,B(2)=1$, the last following from $m(W_3)=1$.

The unique solution to these coupled recurrences is
$$
\boxed{A(r)=r^2-2r+[r\equiv1\pmod3],\qquad
B(r)=r^2-r-[r\equiv2\pmod3].}
$$
To verify it, substitute the two expressions into the recurrences and distinguish the three residues of $m\pmod3$. They satisfy both recurrences and starting values; uniqueness is induction, first determining $A(m+1)$ and then $B(m+1)$. The Lean proof verifies the three residue cases symbolically and establishes uniqueness for every natural index.

## 6. Arithmetic Möbius inversion

Apply classical divisor Möbius inversion:
$$
E(r)=\sum_{d\mid r}\mu_a(r/d)\big(d^2-2d+[d\equiv1\pmod3]\big),
$$
$$
O(r)=\sum_{d\mid r}\mu_a(r/d)\big(d^2-d-[d\equiv2\pmod3]\big).
$$
The identity $\sum_{d\mid r}\mu_a(r/d)d=\varphi$r$$ follows from
$\sum_{d\mid r}\varphi$d$=r$. This proves the formulas of Section 1.
The appearance of the Jordan totient $J_2$r$=r^2\prod_{p\mid r}(1-p^{-2})$ accounts directly for the observed dependence on prime divisors.

## 7. Global banding fails under either normalization

Let $M(N)=|m(W_N)|$. In the source Section 5, Conjecture 21 assigns the classes $12n+4,12n+5$ to a band strictly below the classes $12n,12n+1,12n+8,12n+9$, among other requirements. As printed its even- and odd-index normalizations are $M(N)/N^2$ and $M(N)/(N^2+N)$.

The exact divisor sums give $E(9)=60,O(7)=42$, hence $M(16)=60,M(13)=42$.
The lower third band contains $60/256=15/64$ while the higher top band contains $42/182=3/13$, with $15/64>3/13$. No choice of strictly separated band endpoints is possible.

The reported empirical constants suggest a possible normalization typo. To address this without assuming the authors' intentions, consider instead the explicit variant:
$$
E_h(2m)=M(2m)/m^2,\qquad O_h(2m+1)=M(2m+1)/(m^2+m).
$$
Keep all the residue classes and the universal quantifier $n\ge1$ unchanged. This variant is false too. The divisor sums give $E(12)=87$ and $E(70)=3408$, so the first-band value at $N=22=12\cdot1+10$ is $87/121$, and the second-band value at $N=138=12\cdot11+6$ is $3408/4761$. But $87\cdot4761=414207>412368=3408\cdot121$. A second conflict is $E_h(16)=15/16>E_h(768)=1435/1536$, between the third and top bands.

Both disproofs follow from the exact all-length formula, not numerical conjecture or unverified computation. They do not disprove a different statement requiring separated bands only for all sufficiently large $n$.

## 8. Formal verification and sources

The Lean development verifies actual normalized deletion, the finite principal Möbius recursion, canonical path-block uniqueness, exact packing, the repeated-family cancellation, phase symmetry, finite sums, the recurrence and arithmetic inversion. The conclusions use only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. No source theorem is assumed as an axiom. The three selected conclusions are in `Solution.lean`; the independent source statement and the potential normalization correction are in `Challenge.lean`. The solution uses Lean's ordinary kernel and mathlib arithmetic Möbius inversion.

- Robert Brignall and David Marchant, [The Möbius function of permutations with an indecomposable lower bound](https://doi.org/10.1016/j.disc.2018.02.012), Discrete Mathematics (2018), [arXiv:1710.03122v2](https://arxiv.org/abs/1710.03122v2).
- David Marchant, [On the Möbius function of permutations](https://oro.open.ac.uk/70775/1/Thesis.pdf), Chapter 4, Conjecture 25 and p.62 (prime-number connection).
- A. Burstein, V. Jelínek, E. Jelínková and E. Steingrímsson, The Möbius function of separable and decomposable permutations, Journal of Combinatorial Theory, Series A 118 (2011), 2346–2364 (prior decomposable results).
- Targeted prior-art search revealed the earlier recursive method and the published open research direction, but no earlier all-length Jordan-totient closed formula. We make no claim of author endorsement or human peer review.

## Related prior observation

An independent [ProbXiv entry dated August 17, 2026](https://probxiv.com/problems/the-mobius-function-of-permutations-with-an-indecomposable-lower-bound) records a model-generated counterexample to the distinct printed Conjecture 20, concerning the odd-length indexing. We credit it as a prior observation and do not claim that result. The present general Jordan-totient formula and the two Conjecture 21 banding disproofs address a different statement.
