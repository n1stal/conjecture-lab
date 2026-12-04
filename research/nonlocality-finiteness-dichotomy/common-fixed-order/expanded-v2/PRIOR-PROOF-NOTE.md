# Historical proof note (from the earlier 12-module archive)

The verification status references in this preserved note concern the earlier common-order package. See README.md and manuscript/paper.pdf for the expanded 16-module replay and current scope.

# Exact interconversion in a common causal order

Mathematical proof. December 4, 2026.
Prepared for Jaime Nistal with substantial AI assistance (Codex).
**The exact almost-sure common-definite-order criterion (including arbitrary probability tapes) and the finite counting/TV/abstract-permutation endpoints in README.md are strict Lean, with fresh independent replay of all twelve source files. Other mathematical extensions are explicitly not part of that checked source. No registration or priority claim.**

## Source and precise scope

Bodor, Kálmán and Koniorczyk, *Error-free interconversion of nonlocal boxes*,
Phys. Rev. A **106**, 012223 (2022), arXiv:2201.09554v2, conclusion §IV,
p. 5, asks whether exact interconversion is possible without their crossed
wiring. Section I, p. 2, describes crossed wiring as different definite
causal orders on the two sides. Their resource is the standard extremal
binary-input $d$-box,

$$
\Pr(a,b\mid x,y)=d^{-1}{\bf1}_{b-a=xy\pmod d},
\qquad x,y\in\{0,1\},\quad a,b\in\mathbb Z/d.
$$

Their crossed protocol consumes pairs of boxes and may repeat until a
jointly detectable termination event. Section II A explicitly credits
Barrett, Linden, Massar, Pironio, Popescu and Roberts,
*Nonlocal correlations as an information-theoretic resource*,
Phys. Rev. A **71**, 022101 (2005), arXiv:quant-ph/0404097, Protocols 1–3,
for product construction, exact divisor reduction, and finite approximation.
The finite nonuniversality proof by Dupuis, Gisin, Hassidim, Méthot and
Pilpel, *No nonlocal box is universal*, J. Math. Phys. **48**, 082107
(2007), arXiv:quant-ph/0701142v2, Theorems 1 and 4, must likewise be
credited (the earlier uniform-output proof is Dupuis, Gisin and Méthot,
arXiv:quant-ph/0609166). The advance here is the absence of a finite
stopping bound in one fixed common causal order, the measurable
whole-transcript formulation, and the sharp finite/expected-cost error
tradeoff.

A common-order protocol here has a fixed shared ordered list of independent
resource boxes, with sizes $d_0,d_1,\ldots\ge2$. The two parties may choose
their binary input to the next box by arbitrary functions of their own
external input, private/shared randomness and all their own preceding
outcomes. They may halt at different stopping times, almost surely finite,
and their final output depends only on the local input, local tape and
local history. Pad unused resource positions after local stopping by any
fixed dummy input; it has no effect on an already declared output.
No message, timing signal, or postselected common success oracle is
available. For the expected-cost statement the cost is the largest number
of consecutive resource positions queried on either side; omitted positions
are not free sparse skips. The fixed-order setting includes arbitrary
adaptivity of inputs. It does **not** claim an impossibility for the
crossed protocol of the source, or for a broader undefined notion of
branch-dependent partially ordered wiring. Identically typed boxes queried
in a genuinely common sequence can always be relabeled by the sequence
positions.

Write $D_n=\prod_{j<n}d_j$, including $D_0=1$.

**Theorem 1.** A target $e$-box ($e\ge2$) is exactly simulable with
almost-surely finite stopping in the above common-order resource sequence
if and only if $e\mid D_n$ for some finite $n$. The necessity remains
true for arbitrary measurable local outputs of the entire countably
infinite transcripts, without assuming that they are obtained by a finite
stopping rule. For a homogeneous source $d$, this is equivalent to every
prime divisor of $e$ dividing $d$. In particular, no amount of same-order
PR (2-) boxes, even with unbounded almost-surely finite stopping time, can
exactly realize a 3-box.

This settles the universal exact interconversion question in the fixed
common causal-order model: conversions with the divisibility property are
possible (by the finite product construction); those without it are
impossible even with unlimited same-order use.

## 1. The genuine transcript transformation

Fix deterministic local tapes. Randomized protocols will be dealt with
below. Let

$$
\Omega_n=\prod_{j<n}\mathbb Z/d_j,\qquad
\Omega=\prod_{j\ge0}\mathbb Z/d_j
$$

with uniform finite and uniform independent product laws. Alice's input
selected at round $j$ is $f_x(a_{<j})\in\{0,1\}$ and Bob's is
$g_y(b_{<j})\in\{0,1\}$. The actual joint experiment for external inputs
$x,y$ is obtained by choosing a uniform Alice transcript $a\in\Omega$,
and recursively setting

$$
b_j=a_j+f_x(a_{<j})g_y(b_{<j})\pmod {d_j}. \tag{1}
$$

This is exactly the independent source-box law, conditional on the past.
It defines $T_{xy}:\Omega\to\Omega$ from Alice to Bob. The inverse,
given $b$, solves for $a_j$ successively by subtracting the already-known
product. Thus both finite prefixes are uniformly distributed and each
$T_{xy}$ and its inverse preserve prefix lengths and cylinders.

A triangular translation on a length-$n+1$ history has the form
$(a,z)\mapsto(S(a),z+c(a))$, where $S$ is triangular on length $n$
and $c$ takes values in $\mathbb Z/d_n$. At length zero take the identity.
Composition of $(S,c)$ after $(R,k)$ is $(S\circ R,k+c\circ R)$;
the inverse of $(S,c)$ is $(S^{-1},-c\circ S^{-1})$. Therefore the four
maps from (1), their inverses and compositions are triangular translations.

On level $n$, every such map has order dividing $D_n$. Induct on
$n$: the power $D_n$ of a level-$n+1$ map fixes its first $n$ digits,
and hence translates only its last digit by a constant for each prefix.
A further power $d_n$ fixes this digit. The zero-level case is immediate.
In particular, for

$$
 T=T_{01}^{-1}T_{11}T_{10}^{-1}T_{00} \tag{2}
$$

we have

$$
(T^{D_n}a)_{<n}=a_{<n} \tag{3}
$$

at every level and on the infinite histories.

## 2. The four-input cocycle

Exact target support means, for all four pairs of inputs,
$B_y(T_{xy}a)=A_x(a)+xy\pmod e$ almost surely. The maps are measure
preserving, so intersections of these events and their finitely many
transported versions still have measure one. Follow the four histories
$a$, $b_0=T_{00}a$, $a_1=T_{10}^{-1}b_0$,
$b_1=T_{11}a_1$, $a'=T_{01}^{-1}b_1$.
The four equations give

$$
 A_0(a)=B_0(b_0)=A_1(a_1),\qquad
 B_1(b_1)=A_1(a_1)+1=A_0(a').
$$

Consequently

$$
 A_0(Ta)=A_0(a)+1\pmod e. \tag{4}
$$

Starting the same cyclic walk at **any** of the four roles instead
of Alice 0 gives the conjugate triangular map and the same increment
$+1$. This will also be used in the cost theorem.

## 3. Arbitrary almost-sure stopping: two proofs

A stable local halting prefix $s$ has a fixed output on every extension.
Every length-$n$ cylinder has positive mass $1/D_n$. Almost-sure stopping
implies that every finite prefix can be extended to a halting prefix.

Take any Alice 0 halting prefix of length $n$ with value $v$.
Its cylinder $C_s$ has positive measure and (3) preserves it.
Iterate (4) $D_n$ times (a finite iteration of almost-sure identities).
Both the initial and final output are $v$ on $C_s$, so $D_n=0\pmod e$.
This actually holds for every actual positive cylinder at which any of the
four roles halts, by using the corresponding conjugate cyclic walk.

There is a fully finite-prefix proof suitable for Lean. Exact support
implies the support equation for **every** pair of corresponding prefixes
on which both local outputs have been declared; otherwise that pair
would give a positive-mass cylinder of incorrect outputs. A stable
dense halting predicate $H$ remains stable and dense after precomposition
by an invertible prefix-compatible map $Q$: extend the image prefix to
a halt and pull the extension back by $Q^{-1}$. Any finite list of
stable dense predicates has a common extension of a given prefix, by
successively extending to meet them.

Apply this to the four role contexts of the walk (2) for
$j=0,\ldots,D_n$ starting at the halting prefix $s$. We obtain one
longer word $t$ on which every required local output exists. The four
literal support relations give $A_0(T^{j+1}t)=A_0(T^jt)+1$ for
$0\le j<D_n$. The first and last histories have the same prefix $s$ by
(3). Thus $v=v+D_n\pmod e$. No common finite bound on the stopping
time is assumed.

For arbitrary shared/private randomized tapes, pre-sample the tapes
independently of the resources. Exact total support and almost-sure
stopping give both properties for almost every fixed tape, by
nonnegativity and Fubini, simultaneously for the four input pairs.
Take one such tape and apply the preceding proof. The tape law need
not have finite or countable support.

## 4. Even arbitrary measurable whole-transcript outputs

Let $f(a)=\exp(2\pi i A_0(a)/e)$ and $\zeta=\exp(2\pi i/e)$.
Equation (4) gives $f\circ T=\zeta f$ almost surely. Let
$\mathcal F_n$ be the finite-prefix sigma algebra and
$f_n=\mathbb E(f\mid\mathcal F_n)$. Prefix compatibility in both
directions and measure preservation imply

$$
 \mathbb E(f\circ T\mid\mathcal F_n)
 = (\mathbb E(f\mid\mathcal F_n))\circ T.
$$

To see this, test on every prefix cylinder and change variables under
$T$. Hence $f_n\circ T=\zeta f_n$. Equation (3) fixes every
$\mathcal F_n$-measurable function under $T^{D_n}$. If $e\nmid D_n$,
then $\zeta^{D_n}\ne1$, giving $f_n=0$. If no prefix product is
divisible by $e$, every $f_n=0$. But the finite-prefix sigma algebras
generate the product sigma algebra, and conditional expectations
converge in $L^2$ by density of cylinder simple functions. This
contradicts $|f|=1$. The randomized case is reduced to deterministic
tapes as before. This analytic extension is proved mathematically;
it has not separately been formalized in Lean.

## 5. Exact finite construction and optimal finite error

The mixed-radix construction of Barrett et al., Protocol 1, uses the
least significant box first. Alice supplies $x$ to round $j$ exactly
when every earlier Alice digit is maximal, otherwise 0. Bob can input
$y$ at every round. If $\alpha,\beta$ are the ordinary integers
represented by the two transcripts, then

$$
 \alpha\in\{0,\ldots,D_n-1\}\text{ uniformly},\qquad
 \beta=(\alpha+xy)\bmod D_n. \tag{5}
$$

A carry of 1 is forwarded only across a maximal Alice digit. Output
$\alpha\bmod e,\beta\bmod e$. If $e\mid D_n$, these have exactly the
target difference and uniform residues. If $e\nmid D_n$, the relation
fails only at the single rollover $(x,y,\alpha)=(1,1,D_n-1)$. The
finite exact sufficiency and the convergent approximation are known;
we prove the matching optimal error against every adaptive wiring.

**Theorem 2.** With only the first $n$ resources available, the minimum
average-input and the minimum worst-input total-variation errors
(with independent shared randomness allowed) both equal

$$
g_n=\begin{cases}
0,&e\mid D_n,\\
1/(4D_n),&e\nmid D_n.
\end{cases} \tag{6}
$$

The input average is uniform over the four pairs. Total variation between
finite laws is half their $\ell^1$ distance.

For any fixed tape, if all four-input support equations were true on the
finite uniform transcripts, the cocycle and exponent imply $e\mid D_n$.
Otherwise at least one of the $4D_n$ equally likely input/history pairs
fails. The support failure mass is a lower bound on total variation
from the target, since the target gives those forbidden outcomes mass
zero. Averaging over arbitrary tapes preserves the lower bound.
Worst-input error is at least average-input error.

The finite lower bound in fact holds even for **arbitrary finite adaptive
crossed order**, with each party querying each of the same $n$ labeled
resources at most once. Pad unused labels by dummy final actions.
Given a complete labeled Alice outcome vector, compute Alice's inputs
along her own adaptive order, and then Bob's outputs along his adaptive
order using the box translation equations. The inverse computes Bob's
inputs first and then Alice's outputs. This gives a permutation of
the $D_n$ uniformly distributed labeled Alice assignments; each valid
complete assignment has probability $1/D_n$, the exact product of
reciprocal source alphabet sizes. The loop (2) is now an arbitrary
permutation, not necessarily triangular. Exact support forces every
cycle length to be divisible by $e$, and their sum is $D_n$.
This includes input- and outcome-dependent finite local orders. It
does not extend the **unbounded** obstruction to crossed order.

More precisely, for any four given bijective finite transcript pairings,
let $r$ be the number of cycles of $T$ whose lengths are not divisible
by $e$. Each such cycle forces a failed increment. The union bound over
transported support defects therefore gives at least $r$ total support
defects over the four inputs. This count is exactly attainable for those
pairings: label $A_0$ successively $0,1,\ldots,L-1\pmod e$ around
each cycle of length $L$. Define
$B_0=A_0\circ T_{00}^{-1}$,
$A_1=B_0\circ T_{10}$,
$B_1=A_1\circ T_{11}^{-1}+1$.
Then the 00,10,11 relations are exact; the 01 relation fails precisely
when the loop increment does. The fixed-pairing optimum is
$r/(4D_n)$.

For the upper bound in (6), use (5) and add one independent uniformly
shared residue to both outputs. In each difference class the first
output becomes uniform. If a fraction $\delta_{xy}$ of histories has
forbidden difference, each legal output pair has probability
$(1-\delta_{xy})/e$, and forbidden pairs have total mass $\delta_{xy}$.
The variation distance is therefore exactly $\delta_{xy}$. This
attains the average-input optimum.

To symmetrize across the inputs, choose shared independent fair bits
$s,t$, and use flipped inputs $x'=x\oplus s$, $y'=y\oplus t$.
Let $\eta=(-1)^{s+t}$. For the simulated outputs $A,B\in\mathbb Z/e$
return

$$
\begin{split}
 A'&=\eta A+\eta t(-1)^s x+\eta st,\\
 B'&=\eta B-\eta s(-1)^t y.
\end{split}
$$

These corrections are local. Expanding $x'=s+(-1)^s x$ and
$y'=t+(-1)^t y$ shows $B'-A'=xy$ exactly when $B-A=x'y'$.
For every actual input pair, the inner pair 11 occurs with probability
1/4. With the independent common additive residue, the law has
variation error $g_n$ at each input, attaining the worst-input optimum
too. At $n=0$, $D_0=1$, and this gives the usual $1/4$ optimum.

## 6. Exact expected consecutive-round tradeoff

Suppose a randomized common-order protocol stops almost surely (not
necessarily exactly), and has expected queried consecutive-round count
at most $M\ge0$, averaged over the fair external inputs and its
randomness. Count the maximum of the two local consecutive stopping
lengths. The same conclusion holds when the expected budget $M$ is
imposed on each input pair.

Fix a tape on which all four roles halt almost surely. Let $n_0$ be the
shortest halting-prefix length among **all four** roles. On that
selected cylinder $C$, its output is fixed. Base the cyclic walk (2)
at that role, with increment $+1$. The induced prefix orbit at length
$n_0$ has size $L\mid D_{n_0}$. Its cylinders
$C,TC,\ldots,T^{L-1}C$ are disjoint, each of mass $1/D_{n_0}$, and
$T^LC=C$. If $e\nmid D_{n_0}$ then $e\nmid L$. Thus for every
history in $C$ outside irrelevant null sets at least one of the $L$
loop increments fails. If $E$ is the failed-increment event, then

$$
\sum_{j<L}\mu(E\cap T^j C)
=\int_C \sum_{j<L}{\bf1}_{E}(T^ja)\,d\mu(a)
\ge \mu(C)=1/D_{n_0}.
$$

By disjointness $\mu(E)\ge1/D_{n_0}$. The four-input cocycle
calculation, now using a union bound, yields
$\mu(E)\le\sum_{x,y}\delta_{xy}$ with $\delta_{xy}$ the actual
support failure probability. Hence the tape's average error is at least
$g_{n_0}$ (trivial when $e\mid D_{n_0}$).

Every actual local stopping length at every input is at least the tape's
$n_0$, so $\mathbb E n_0\le M$. Almost every tape has the required
almost-sure stopping property. The sequence $g_n$ in (6) is decreasing
and discretely convex: while nonzero, $g_{n+1}\le g_n/2$ since
$d_n\ge2$; each drop is at least $g_n/2$, and the next drop at most
$g_{n+1}\le g_n/2$. This includes the final drop to zero and the
zero tail. Denote its continuous piecewise-linear interpolation by
$\widetilde g$. It is convex and nonincreasing, so Jensen gives

$$
 \text{average TV error}\ge\mathbb E g_{n_0}
 =\mathbb E\widetilde g(n_0)
 \ge\widetilde g(\mathbb E n_0)\ge\widetilde g(M). \tag{7}
$$

The worst-input error has the same lower bound.

It is attainable: use the shared random fixed length
$\lfloor M\rfloor$ or $\lceil M\rceil$ with the appropriate probabilities
to attain mean $M$, then apply the symmetrized construction above.
When $M$ is integral take that length deterministically. Legal
probabilities in both twirled laws are at most the target probabilities,
so their mixture's variation distance equals its interpolated support
failure. Thus $\widetilde g(M)$ is the exact expected consecutive-round
error tradeoff, for heterogeneous resource sizes too.

If $e\mid D_N$ for the first time, exact conversion requires at least
$N$ positions on every positive-probability local halting cylinder
for almost every tape. Its minimum expected count is exactly $N$.
When the needed prime factors never become available, there is strictly
positive error at every finite expected budget, and §3 also rules out
exact almost-sure stopping with infinite mean count.

## 7. A genuinely matched adaptive resource order

There is a useful strengthening of the impossibility statement. Allow
local choices of the next unused box label to depend on all earlier local
outcomes. Assume that the two *actual* next-label choices coincide at
every compatible paired history before either party has halted. This is
not the same as choosing a common order retrospectively, depending on the
other party's outcomes. Each label has a fixed finite alphabet size
at least two.

Fix a good pair of deterministic tapes, as in §3, and take a shortest
halting history of length \(n\), over all four roles and all their
possible local histories. Up to depth \(n\) the four roles define finite
rooted trees of actual local outcome histories. No role halts above that
depth. At every paired node the chosen label agrees and its conditional
outputs are translated by the product of two binary inputs. Consequently
each \(T_{xy}\) is a tree isomorphism through level \(n\), preserving the
sequence of labels on every path and translating the next outcome.

The cyclic walk starting at the role with the chosen shortest halting
history is therefore a tree automorphism preserving every path's label
sequence. At the selected prefix \(s\) its orbit length divides the
product \(D(s)\) of the alphabet sizes along that path. To prove this,
first raise the automorphism to the root's alphabet size. It fixes the
first outcome and acts on the next outcome at that node by a translation.
Raise further to the next node's alphabet size, and continue. All the
earlier nodes remain fixed; preservation of the label sequence guarantees
the same alphabet at the node being fixed.

At a paired prefix, the remaining resources are untouched independent
resources. Each party's local conditional final-output law given both
prefixes equals its conditional law given just its own prefix, by local
nonsignalling. Exact support implies that these conditional output laws
are translates by \(xy\). The cyclic walk thus translates the local
conditional law by one. At \(s\) that law is a point mass because the role
has halted, and the \(D(s)\)-th power fixes \(s\). It follows that
\(e\mid D(s)\).

In particular genuinely matched adaptive order is still incapable of
converting indefinitely many PR boxes into a 3-box. The argument even
permits different orders of the remaining resources *after* the first
actual local halt. This strengthening is mathematical only at present.

## 8. A three-PR output-dependent-order protocol

The 2022 paper also asks for a useful three-resource protocol in which
the order of some queries depends on earlier outcomes. The following
construction, independently audited, answers that question directly and
clarifies why the word “order” matters in Theorem 1.

Take three independent PR boxes labelled \(R,S,T\). Bob supplies \(y\)
to all three, without using any earlier outputs to choose these inputs.
For \(x=0\), Alice also has predetermined zero inputs. For \(x=1\),
Alice first queries \(R\) with input one. If its outcome \(r=0\), she
queries \(S\) with input zero, then queries \(T\) with input one precisely
when the outcome \(s\) of \(S\) was zero. If \(r=1\), she instead
queries \(T\) with input zero, then queries \(S\) with input one precisely
when the outcome \(t\) of \(T\) was one.

For inputs other than \(x=y=1\), the raw Bob and Alice triples are equal.
For \(x=y=1\), the actual map on the uniform labelled Alice outcome
\((r,s,t)\) is
\[
 (r,z)\longmapsto (r\mathbin{\oplus}1,t_r(z)),\qquad z=(s,t),
\]
where \(t_0\) swaps \(00,01\) and \(t_1\) swaps \(01,11\), fixing
the other words. Its six-cycle is
\[
 (0,00)\ \to\ (1,01)\ \to\ (0,11)\ \to\ (1,11)\
 \to\ (0,01)\ \to\ (1,00)\ \to\ (0,00).
\]
The remaining cycle swaps \((0,10)\) and \((1,10)\).

Each party calls the round a success exactly when its own two-bit tail
is not \(10\), so success agrees without any communication for every
input pair. On success output the six-cycle position modulo 3. The
success-conditioned law is the uniform 3-box: there are exactly two
successful raw words for each output value, and the cycle advances by
one precisely at input \(11\). Success has probability \(6/8=3/4\).
Repeating independently until success has almost-sure termination and
expected resource count \(3/(3/4)=4\).

The earlier two-box crossed protocol of Bodor et al. already gives
PR-to-3 conversion with expected \(8/3\) resources. The present example
is useful because it has output-dependent **label order** on Alice's
side and no dependence of Bob's inputs on his earlier outputs, not
because it improves that crossed resource count. If “without crossed
wiring” is interpreted as the absence of opposite local dependency edges
rather than as a common definite order, this example gives an affirmative
conversion in that broader class. Ex-post reordering of Bob's parallel
queries is not an actual matched adaptive strategy. Thus the precise
common-order impossibility and this output-dependent-order possibility
are complementary, not contradictory. No claim of coherently controlled
quantum indefinite causal order follows from this classical adaptive
box protocol.

## 9. Crossed parity: exact general permutation boxes

A further independently audited companion gives a polynomial simulation
of an arbitrary bipartite permutation box. It is included here to record
the distinction from common-order conversion; its physical formal source
is owned separately.

Let finite nonempty input sets be \(X,Y\) and the output labels be
\([d]\), with the target \(b=\pi_{xy}(a)\) for a uniform \(a\) and
permutations \(\pi_{xy}\). For \(d>1\), choose an injective binary code
of length \(k=\lceil\log_2d\rceil\). Fix any fallback decoded label for
an invalid word. Use independent PR boxes \(U_{x',j}\) and \(V_{y',j}\)
for each code bit and the indicated input labels.

Alice first queries all \(U\) boxes with inputs \({\bf1}_{x=x'}\).
XOR their outcomes over \(x'\) to obtain a word \(u\) and decode it as
\(a\). She next queries the \(V\) boxes using the bits of
\(\mathrm{enc}(\pi_{x,y'}(a))\). Bob reverses the roles: query all
\(V\) first with inputs \({\bf1}_{y=y'}\), XOR his outcomes over \(y'\)
to get \(v\) and decode \(b\); his later \(U\) inputs are the bits of
\(\mathrm{enc}(\pi_{x',y}^{-1}(b))\).

The early outcomes on the two sides concern disjoint independent boxes.
Hence \(u,v\) are independent uniform \(k\)-bit words. The PR equations
give the late XOR words on Alice and Bob as
\[
 w=v\oplus\mathrm{enc}(\pi_{xy}(a)),\qquad
 z=u\oplus\mathrm{enc}(\pi_{xy}^{-1}(b)).
\]
Alice succeeds if \(u\) is valid and \(w=0\); Bob succeeds if \(v\)
is valid and \(z=0\). Either condition implies the other, including when
fallback decoding would have been used. There are exactly \(d\) successful
pairs \((u,v)\) among \(4^k\), giving success probability
\(p=d/4^k\) independent of the input pair, and conditional uniform
permutation-box law.

Each round costs \(N=k(|X|+|Y|)\) resource boxes. Repetition has
expected cost \(N/p\le4dk(|X|+|Y|)\). Truncation after
\(\lceil(4^k/d)\ln(1/\varepsilon)\rceil\) rounds gives worst-input TV
error at most \((1-p)^R\le e^{-pR}\le\varepsilon\); the unsuccessful
outcome may be any local fallback. All these finite rounds can be queried
in just two local batches, using the first shared successful round.
For \(d=1\) the target is local and costs no PR box.

For any rational finite bipartite nonsignalling table, clear all
denominators by a common integer \(d\). For each Alice input separately,
partition \(d\) labels into output classes of the specified marginal
counts, and do the same for Bob. For each input pair, partition the
classes into cell counts and match the corresponding sublabels by a
permutation. This is the uniform permutation lift of Forster and Wolf,
Lemma 5; local coarse-graining gives the original table. An arbitrary
real finite nonsignalling table is a convex combination of rational
vertices of its finite rational polytope, so shared randomness extends
the exact finite-expected-cost simulation to every such table. The
polynomial truncation for a permutation target addresses the resource
bound question at the end of §III of Forster--Wolf (arXiv:0808.0651);
finite approximation and the rational permutation lift are their prior
results.

The positive constructions here are mathematical results pending
independent strict verification and comprehensive priority review.

## 10. Status and references

The accompanying private Lean source drafts model literal heterogeneous
finite histories, actual recursive local inputs and box outputs, stable
stopping, cumulative finite-cylinder probabilities, the four-input
triangular-map exponent/dense-context proof, finite support-error lower
bound and concrete mixed-radix upper bound, and actual counted
probability laws with independent shared additive coins. They have **not
yet been kernel-replayed**. The additional measurable, crossed-order
finite, fixed-pairing, input-symmetrization and expected-cost results
above are mathematical; separate formal endpoints may be constructed
later. No unsupported priority claim is made. In particular the finite
nonuniversality and product/divisor construction are not new, the
2022 crossed protocol is not contradicted, and the distinguishing
hypothesis in the new unbounded obstruction is the common fixed causal
order or the genuinely matched adaptive-label condition above. The
output-dependent label-order and crossed-parity constructions in §§8–9
use different physical hypotheses.

Primary references:

1. A. Bodor, O. Kálmán and M. Koniorczyk, Phys. Rev. A 106, 012223
   (2022), [arXiv:2201.09554v2](https://arxiv.org/abs/2201.09554v2),
   §I, §II A and §IV. DOI 10.1103/PhysRevA.106.012223.
2. J. Barrett, N. Linden, S. Massar, S. Pironio, S. Popescu and
   D. Roberts, Phys. Rev. A 71, 022101 (2005),
   [arXiv:quant-ph/0404097](https://arxiv.org/abs/quant-ph/0404097),
   Protocols 1–3. DOI 10.1103/PhysRevA.71.022101.
3. F. Dupuis, N. Gisin, A. Hassidim, A. A. Méthot and H. Pilpel,
   *No nonlocal box is universal*, J. Math. Phys. 48, 082107 (2007),
   [arXiv:quant-ph/0701142v2](https://arxiv.org/abs/quant-ph/0701142v2).
   DOI 10.1063/1.2767538.
4. F. Dupuis, N. Gisin and A. A. Méthot, earlier uniform-output
   nonuniversality version,
   [arXiv:quant-ph/0609166v1](https://arxiv.org/abs/quant-ph/0609166v1).

5. M. Forster and S. Wolf, *Bipartite units of nonlocality*,
   Phys. Rev. A **84**, 042112 (2011),
   [arXiv:0808.0651](https://arxiv.org/abs/0808.0651), §II A, Lemma 5,
   and the resource-bound question at the end of §III.
