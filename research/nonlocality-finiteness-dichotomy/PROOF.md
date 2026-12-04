# No finite set of finite nonlocal resources is universal even for finite quantum Bell games

**Private mathematical manuscript, 4 December 2026.** This is an exact proof for finite-input, finite-output bipartite nonsignalling resources used independently, with arbitrary finite local adaptive wirings and ordinary shared or private randomness. No public priority or registry claim is made. The proof strengthens the target class in Dupuis–Gisin–Hasidim–Méthot–Pilpel (2007); it is not a restatement of their nonquantum target result. The source-only Lean port is not yet mechanically checked; it includes a raw labelled adaptive wiring model, the exact resource marginal law, the entire finite-field construction, and the actual complex PVM/Born witness.

## Theorem

Let `S` be any finite list of bipartite nonsignalling boxes with finite input and output alphabets. The box entries can be arbitrary real probabilities. There exists a single **finite bipartite Bell correlation** $P_S$, realized by rank-one projective measurements on a finite-dimensional complex maximally entangled state, with the following property:

*No number of independent copies of the boxes in `S`, used in a finite local adaptive wiring with ordinary shared/private randomness but no communication or postselection, can reproduce $P_S$ exactly.*

In fact the same finite Bell game, whose forbidden outcomes are the orthogonal ray pairs of these projective measurements, cannot be won perfectly by any such wiring. The input and output alphabets of $P_S$ do not depend on the permitted number of resource calls. Arbitrarily large finite bounds are all excluded at once. This also allows a finite resource budget sampled by ordinary randomness before the inputs are supplied; it does not assert anything about unbounded stopping based on resource output histories.

As an explicit example, the usual binary PR box cannot simulate a fixed maximally entangled **dimension twelve** experiment with at most $2048$ labelled settings and twelve outcomes per side, no matter how many finite copies it is given. An experiment with labelled duplicate measurement settings is perfectly legitimate. We do not assert optimal dimension or number of settings.

## 1. The arithmetic of a wiring

Write $R=\mathbb Z[m_1,\ldots,m_s]\subset\mathbb R$, where $m_1,\ldots,m_s$ list the finitely many single-party marginal probabilities of the resources in $S$. They include all local input values of each resource type. The same argument works with just Alice's marginal list.

Fix all ordinary random coins in advance, including ordinary private coins. The remaining protocol uses only independent resource calls and deterministic local control. Every local final outcome probability, for any fixed local input, lies in $R$.

Indeed, a deterministic finite local decision tree has a leaf for its final output, and its internal nodes choose a fresh labelled resource and its local input. An output of the resource chooses the next node. Its local branch weights are the marginal probabilities $m_j$, by nonsignalling and independence. A local terminal probability is calculated by finite sums of products of branch weights. Equivalently this follows by induction on the tree: at a leaf the probabilities are 0 and 1, and at a query they are `sum_outcome m(outcome) × child_prob(outcome)`. All these operations preserve $R$.

This includes different adaptive query orders on the two ends. For clarity, preallocate a finite labelled reservoir of each resource type large enough for all branches of the fixed protocol; after the final output pad the unused labels with arbitrary local inputs and ignore their outputs. Every label is used once at each end. The conventional joint wiring law on full labelled output transcripts is
\[
\prod_{k=1}^K S_k(a_k,b_k\mid x_k(a),y_k(b)),
\]
where the local input at label $k$, and each local ordering, are evaluated by following the deterministic decision tree on its own labelled transcript. This law can be obtained by running all Alice queries first with their marginal probabilities, followed by all Bob queries with the corresponding conditional probabilities for each box. A branch of zero Alice marginal has zero joint mass; conditionals there are irrelevant. On positive branches the marginal factors cancel exactly, yielding the displayed product. The reverse Bob-first construction gives the identical product law. Thus local transcripts have the stated local marginal tree laws, and the effective joint output behaviour is normalized, nonnegative and nonsignalling. We require no common fixed query order and no restriction on the real entries of each box.

If shared/private randomness gives a mixture of conditional behaviours and a finite list of forbidden cells has total probability zero, then each forbidden cell has conditional probability zero almost surely. Their finite intersection still has probability one. In particular, there is a conditioned deterministic protocol that avoids all forbidden cells. The argument below excludes that deterministic protocol without regard to the original distribution of coins. For any fixed finite budget and finite setting sets, there are only finitely many deterministic local trees, so one can equivalently group ordinary random coins into a finite mixture. A finite budget depending on pre-sampled coins is also covered, seed by seed.

This marginal-ring principle is the same arithmetic mechanism as the proof of Theorem 4 in Dupuis et al. [1]. The finite-input hypothesis here ensures the collection of marginal numbers is actually finite even when the marginal law depends on the local input.

## 2. Only finitely many prime inverses are available

**Lemma.** A finitely generated subring $R\subset\mathbb R$ contains $1/p$ for only finitely many prime integers $p$.

This consequence is already contained in Dupuis et al. [1, Lemma 3 and proof], via transfer between algebraically closed fields. Here is an alternative algebraic proof. Choose a maximal algebraically independent sublist $t_1,\ldots,t_r$ of the given finite generators over `Q`. Every remaining generator is algebraic over the rational function field $\mathbb Q(t_1,\ldots,t_r)$, so it satisfies a monic equation over that field. Choose a single nonzero integer polynomial $F\in\mathbb Z[t_1,\ldots,t_r]$ clearing all denominators in the finitely many monic equations. In particular the coefficients of the equations lie in
\[
B=\mathbb Z[t_1,\ldots,t_r,1/F].
\]
All the remaining generators are integral over $B$. Thus the subring $C=B[R]\subset\mathbb R$ is an integral extension of $B$ and contains $R$.

For every prime $p$ except the finitely many dividing all coefficients of $F$, its reduction $\bar F$ is nonzero in the polynomial ring over $\mathbb F_p$. Hence
\[
B/pB\cong\mathbb F_p[t_1,\ldots,t_r,1/\bar F]\ne0.
\]
A prime ideal of $B$ containing $p$ therefore exists. By the lying-over theorem an integral extension has a prime ideal of $C$ above this ideal. Consequently $p$ is a nonunit of $C$ and of $R$. This includes the case $r=0$ (a single integer denominator). ∎

One can also use the constructible-image form of Chevalley's theorem: the image of $\operatorname{Spec}R\to\operatorname{Spec}\mathbb Z$ is constructible and contains the generic point, so it contains a basic open $D$f$$ for some nonzero integer $f$. Every prime not dividing $f$ is then noninvertible. The Lean source draft uses this alternative, with the explicit constructible-set-data theorem available in Mathlib.

## 3. A family of Hadamard matrices with new odd prime divisors

Let $\ell$ be an odd prime larger than every prime inverted in $R$, as well as 2. Set $q=3^\ell$ and $d=q+1$. Since $\ell$ is odd, $d\equiv4\pmod 8$, and $d>4$. Hence it has an odd prime divisor $p$. The multiplicative order of $3\pmod p$ divides $2\ell$ but not $\ell$. As $\ell$ is an odd prime, the order is either 2 or $2\ell$. Order 2 would give $p\mid(3+1)=4$ (an element of order 2 in a finite prime field is $-1$), impossible. Thus its order is $2\ell$, so $p\ge2\ell+1$. In particular $1/p\notin R$.

For this $q\equiv3\pmod4$ a real Hadamard matrix of order $d=q+1$ is provided by Paley's construction [2]. For completeness, let $\mathbb F_q$ be the finite field and $\chi$ its quadratic character with $\chi(0)=0$, $\chi(s)\in\{-1,1\}$ for nonzero $s$, and $\chi(-1)=-1$. Let $A_{xy}=\chi(x-y)$ for $x,y\in\mathbb F_q$. Then $A^T=-A$, and its row and column sums vanish. Moreover,
\[
\sum_z\chi(x-z)\chi(y-z)=
\begin{cases}q-1&x=y,\\-1&x\ne y.\end{cases}
\]
For $x=y$ the nonzero terms are all 1. For $x\ne y$, put $t=(x-z)/(y-z)$ on $z\ne y$, where this is a bijection from $\mathbb F_q\setminus\{y\}$ to $\mathbb F_q\setminus\{1\}$. Quadratic multiplicativity makes the summand $\chi(t)$, and the omitted value is $\chi(1)=1$; the full character sum is zero. This proves the identity. Its equivalent elementary character-count proof is to count $t^2=z(z-1)$ using the factorization `(2z−1−2t)(2z−1+2t)=1`.

Index rows and columns by $\{\infty\}\sqcup\mathbb F_q$, and define
\[
H=\begin{pmatrix}1&\mathbf{1}^T\\\mathbf{1}&A-I\end{pmatrix}.
\]
Every entry is $\pm1$; the first column consists of $+1$. The first row has norm squared $d$ and is orthogonal to every lower row by the zero row sums of $A$. The lower block satisfies
\[
(A-I)(A^T-I)=AA^T-A-A^T+I=(q+1)I-J.
\]
Adding $J$ from the first column gives $dI$, hence $HH^T=dI$. Since this square matrix has an inverse, also $H^TH=dI$. Alternatively one can use the same calculation with the zero column sums and $A^TA=AA^T$.

## 4. The fixed finite physical Bell experiment

Let $G$ be the multiplicative group of all sign vectors in $\{\pm1\}^d$ whose first entry is $+1$, under coordinate multiplication. Its order is $N=2^{d-1}$. Write $h_i\in G$ for row $i$ of $H$.

For each $g\in G$, form the ordered basis
\[
\mathcal B_g=(g\odot h_i/\sqrt d)_{i=1}^d.
\]
It is an orthonormal basis because coordinate signs square to one. In dimension $d$ let Alice and Bob share the actual maximally entangled pure state
\[
|\Phi_d\rangle=d^{-1/2}\sum_{a=1}^d|a\rangle\otimes|a\rangle.
\]
Their setting sets are both $G$. On their chosen settings $g,h$ they each measure the projective measurement onto the corresponding ordered basis (real vectors in complex Hilbert space). The $i$-th projector at $g$ is
\[
E_{g,i}=d^{-1}(g\odot h_i)(g\odot h_i)^T.
\]
These are literal Hermitian rank-one idempotents with sum $I_d$. The normalized Born rule is
\[
P_S(i,j\mid g,h)=\langle\Phi_d|E_{g,i}\otimes E_{h,j}|\Phi_d\rangle
=\frac{\big(\sum_{a=1}^d g_aH_{ia}h_aH_{ja}\big)^2}{d^3}.
\]
Here $h_a$ in the sum denotes the setting vector's $a$-th coordinate, while $H_{ja}$ is the matrix entry. The right side is a rational real probability. In particular, whenever the selected rays are orthogonal, the probability is zero. The resulting cooperative game forbids those orthogonal pairs and accepts every other pair.

## 5. Why the game defeats all finite wirings

Suppose a finite resource protocol wins this game perfectly (or reproduces the exact correlation). Condition ordinary coins as in §1 so that its effective nonnegative nonsignalling behaviour avoids every orthogonal pair. Denote by $A(g,i)$ and $B(h,j)$ its single-party outcome probabilities.

If $g\odot h_i=h\odot h_j=v$, then the outcome $i$ in Alice's basis can coincide only with outcome $j$ in Bob's basis: all other Bob basis vectors are orthogonal to $v$. Conversely $j$ can coincide only with $i$. Hence
\[
A(g,i)=P(i,j\mid g,h)=B(h,j).
\]
The corresponding marginal value of a ray is independent of the context and the party. Every $v\in G$ occurs in some context (in fact for each $i$ exactly once as $g\odot h_i=v$). Define $w(v)$ via any Alice occurrence; §1 gives $w(v)\in R$. Since every basis reports exactly one outcome, for each $g\in G$,
\[
\sum_{i=1}^d w(g\odot h_i)=1.
\]
Sum this equality over every labelled setting $g$. For each fixed row $h_i$, translation $g\mapsto g\odot h_i$ permutes all $N$ sign vectors. Thus
\[
N=d\sum_{v\in G}w(v).
\]
The total $T=\sum_v w(v)$ belongs to $R$, so $T=N/d$. Multiply by the integer $d/p$ to get $N/p\in R$. Since $p$ is odd while $N$ is a power of two, Bézout's identity yields integers $u,v$ with $uN+vp=1$. Consequently
\[
1/p=u(N/p)+v\in R,
\]
contradicting §3. No such conditional deterministic protocol exists and therefore no original mixture does either. ∎

Notice that no Gleason-continuity argument or degree-of-approximation restriction is used. This is a single finite support game for each fixed resource list. The full Born table is stronger than needed for the exclusion.

## 6. Explicit binary PR example and finite-error caveat

For the single binary PR resource, all local marginals are $1/2$, so $R=\mathbb Z[1/2]$ (finite sums of integer multiples of powers of $1/2$). None of the odd prime inverses lies in this ring. Take $q=11$ in the same Paley construction; $d=12$ has $p=3$, and $G$ has $2^{11}=2048$ elements. The resulting exact finite experiment is defeated by every finite independent PR wiring, not only one or two PR boxes.

For a deterministic wiring of at most $K$ binary PR boxes, its joint transcript probabilities are dyadic multiples of $2^{-K}$ (padding queries if necessary). At least one forbidden cell has a probability at least $2^{-K}$. Under uniform independent settings a lower bound for its failure probability is therefore $2^{-K}/N^2$, and the same bound holds under shared randomness if $K$ bounds every protocol in the mixture. This is not a positive error lower bound independent of $K$. Arbitrarily accurate finite PR simulation of a fixed finite nonsignalling correlation is known [7]. Unbounded resource-call protocols with random stopping are not covered, and exact unbounded expected-count interconversion results [8] should not be confused with the finite statement.

### Optional six-dimensional complex example

The same orbit argument works for complex phase vectors from fourth roots of unity, with Bob measuring the conjugated basis. For example the order-six matrix $H_6$ with rows given by these exponents of $i=\sqrt{-1}$ has $H_6H_6^*=6I$:
```
0 0 0 0 0 0
0 2 1 3 3 1
0 1 2 1 3 3
0 3 1 2 1 3
0 3 3 1 2 1
0 1 3 3 1 2
```
Direct fourth-root dot products check orthogonality. This is an instance of the established quaternary complex Hadamard matrices, not a new matrix [14]. Translate each row by arbitrary phase vectors with first entry 1 (a group of cardinality $4^5=1024$); then each context is an actual complex orthonormal basis and the maximally entangled quantum Born probability is the squared absolute inner product of the underlying normalized rays divided by six. The same consistency proof forces $6\sum_v w(v)=1024$ and hence $1/3\in\mathbb Z[1/2]$, impossible. Thus even dimension six suffices for an explicit fixed finite experiment. This does not claim minimality.

## 7. Relation to earlier work and scope

* [1] established the same finitely generated-ring obstruction for general nonlocal boxes. Their excluded target is a mod-$p$ box, not a quantum behaviour. The present theorem supplies actual maximally entangled projective targets, and strengthens to a fixed finite perfect-support game.
* [3] excludes certain *multipartite* quantum correlations from finite bipartite PR simulation; its positive finite bipartite binary-output theorem means a fixed finite binary-output PR obstruction is impossible. Subsequent multipartite Paley graph-state work [9] is also distinct. Our result is bipartite and genuinely multiple-output.
* [4] and especially [5, Theorem 5] give generalized Kochen–Specker obstructions to finite sets of permitted marginal values. The construction in [5, §C.2] illustrating growing non-signalling extreme marginal sets is explicitly superquantum. A finite set of resource marginals can generate an infinite ring, so the finite-value obstruction does not exclude every finite number of resource uses at once. Our group-averaged integer equation does. We credit the contextual consistency mechanism from this earlier line.
* [6, Theorem 1] excludes every quantum-realizable finite-output ordinary resource from simulating some binary Bell correlation. It does not exclude supraquantum resources from simulating the larger quantum class. Here resource boxes are allowed to be arbitrary nonsignalling boxes, including supraquantum ones.
* [10] proves a continuum ququart classical communication obstruction. In any fixed finite scenario the classical participants can simply send input labels; consequently it is not an obstruction for a fixed finite game to every finite nonsignalling-resource budget.
* [11] provides exact finite PR simulation of every fixed pure two-qubit state's binary projective statistics, so there is no contradiction and no claim of a new solution to the two-PR qubit problem.
* The real Hadamard graph colouring pseudo-telepathy protocols of [12] use related sign-vector geometry, and [13] uses complex S-Hadamard matrices for a distinct parity Kochen–Specker construction. We use the complete translated bases and their incidence equation, not the graph colouring game or their parity construction.

A bounded search of these primary sources and targeted recent-work searches found no identical conclusion for fixed finite actual bipartite quantum targets versus arbitrary finite lists of finite nonsignalling resources. This is a provisional priority assessment, not an exhaustive bibliographic theorem. It is a substantive strengthening of the old universality results, not a claim to resolve Gisin's separate two-PR qubit question.

## References

[1] F. Dupuis, N. Gisin, A. Hasidim, A. A. Méthot, H. Pilpel, *No nonlocal box is universal*, J. Math. Phys. 48, 082107 (2007), [quant-ph/0701142v2](https://arxiv.org/abs/quant-ph/0701142v2), doi:10.1063/1.2767538, especially §3 Lemma 3 and Theorem 4.
[2] R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. 12 (1933), 311–320, doi:10.1002/sapm1933121311. The construction is rederived above.
[3] J. Barrett and S. Pironio, *Popescu–Rohrlich correlations as a unit of nonlocality*, Phys. Rev. Lett. 95, 140401 (2005), [quant-ph/0506180](https://arxiv.org/abs/quant-ph/0506180).
[4] R. Ramanathan, *Generalised Kochen-Specker Theorem for Finite Non-Deterministic Outcome Assignments*, npj Quantum Inf. 10, 99 (2024), [2402.09186v2](https://arxiv.org/abs/2402.09186v2), doi:10.1038/s41534-024-00895-w, Appendix D.
[5] R. Ramanathan, *Strong O-valued contextuality: ruling out discrete nondeterministic alternatives to quantum theory*, [2607.14931v1](https://arxiv.org/abs/2607.14931v1) (2026), Appendix C.2.
[6] C. A. Graham and W. M. Hoza, *Universal Bell Correlations Do Not Exist*, [1612.05680](https://arxiv.org/abs/1612.05680), Theorem 1.
[7] M. Forster and S. Wolf, *Bipartite Units of Nonlocality*, [0808.0651](https://arxiv.org/abs/0808.0651).
[8] A. Bodor, O. Kálmán, M. Koniorczyk, *Error-free interconversion of nonlocal boxes*, [2201.09554](https://arxiv.org/abs/2201.09554).
[9] A. Anshu and M. Mhalla, *Pseudo-telepathy games and genuine NS k-way nonlocality using graph states*, [1207.2276](https://arxiv.org/abs/1207.2276).
[10] C. de Gois et al., *Quantum communication and Bell nonlocality require infinite classical communication to simulate*, [2609.04182v1](https://arxiv.org/abs/2609.04182v1).
[11] Tang, Wang and Bai, [2610.32319v1](https://arxiv.org/abs/2610.32319v1) (2026), exact finite PR simulation for pure two-qubit states.
[12] D. Avis et al., *A quantum protocol to win the graph colouring game on all Hadamard graphs*, [quant-ph/0509047](https://arxiv.org/abs/quant-ph/0509047).
[13] P. Lisoněk, *Kochen-Specker sets and Hadamard matrices*, [1612.02901v3](https://arxiv.org/abs/1612.02901v3).

[14] *On quaternary complex Hadamard matrices of small orders*, [1204.5160](https://arxiv.org/abs/1204.5160), established quaternary matrix classification and related order-six constructions. The specific matrix above is verified directly.

**Independent mathematical audits:** APPT and Spin independently checked the complete conceptual proof, finite-ring argument, odd prime choice, Paley identity, translated-context consistency, actual Born normalization, shared-randomness treatment and primary-source distinctions; both PASS, 4 December 2026. These are not formal replay receipts. No external publication or outreach.

