# Exact finite simulation of permutation boxes: crossed affine sufficiency and a two-input classification

Jaime Nistal, Conjecture Lab, 4 December 2026. AI-assisted research.

This is a grouped structural companion to the finite-versus-finite-expected
nonlocality theorem, the optimal modular-conversion theorem, and the
common-order monodromy classification. It treats actual finite adaptive
local wirings, rather than arbitrary abstract permutations of tapes.
The statements below are mathematical; exact Lean endpoints and the
source closure are identified at the end. No absolute historical
priority or unrestricted classification of every multi-input
permutation table is asserted.

## 1. Model and results

Let X, Y, D be nonempty finite alphabets and let T_xy be permutations
of D. The uniform permutation box is

    P(a,b | x,y) = (1/|D|) 1[b = T_xy(a)].

The standard mod-q resource (q >= 2) accepts binary inputs u,v and
returns uniform digits alpha,beta in Z/qZ subject to
beta = alpha + uv. Binary q=2 is the PR box. All copies are independent
and each label can be queried at most once by each party. At every
query a party chooses the label and input using only its external
input, ordinary random tape, and already obtained LOCAL outputs.
There is no communication, discarded branch, or postselection.
Separate local query orders, including orders depending on earlier
outcomes, are allowed. Finite-budget means a finite collection of
labels supplied to a run, with a bound independent of their outcomes.
The budget may also be chosen from an ordinary random seed before
any query. This is not the history-dependent almost-sure stopping
model of error-free modular conversion.

Choose reference x0,y0 and set

    rho_x = T_x0y0^{-1} T_xy0,
    sigma_y = T_x0y^{-1},
    g_xy = sigma_y T_xy rho_x^{-1}.

The normalized table has g_x0y = g_xy0 = 1. Its monodromy group is
G = <g_xy> <= Sym(D). Call a finite group or finite abelian alphabet
q-smooth if its order divides q^k for some k (prime support only).

**Theorem A (crossed affine sufficiency).** If A is a finite abelian
group with q-smooth order, and L_xy is any additive automorphism of A
and t_xy any element, the uniform permutation table

    b = L_xy(a) + t_xy

has a bounded exact crossed mod-q simulation, for arbitrary finite
X,Y. The two parties use opposite orders of two finite batches. No
repetition until success is needed.

**Theorem B (group envelope).** Every uniform permutation table whose
monodromy group has q-smooth order has a bounded exact crossed mod-q
simulation, whether or not G is solvable. More generally Theorem A
applies directly to an affine action on a q-smooth abelian alphabet
even when the generated group's order is NOT q-smooth. In contrast,
the previously established common-definite-order classification is
exactly solvability AND q-smooth group order, even when arbitrary
ordinary random tapes and almost-sure finite stopping are allowed.

**Theorem C (complete binary two-input finite criterion).** Suppose
X=Y={0,1}, q=2. Normalize the table as above. Then the only potentially
nonidentity normalized entry is pi = g_11. Let d_1,...,d_r be the
actual cycle lengths of pi, including fixed points as cycles of
length one. There exists an exact simulation by finitely many
independent binary PR boxes, arbitrary adaptive local orders, and
ordinary shared randomness **if and only if**

    gcd(d_1,...,d_r) is a power of 2.

The sufficient construction uses a uniform finite seed and one fixed
finite resource budget; Bob's order is nonadaptive. Necessity holds
even for a distribution of unbounded but finite preselected budgets
and arbitrary integrable ordinary random seeds. In fact the lower
criterion only needs the target's exact forbidden zero cells,
not uniformity of its allowed cells.

These distinctions matter. A table whose nontrivial entry has one
2-cycle and one 3-cycle is finitely PR-simulable: use eight raw
tapes, allocate (c_2,c_3)=(4,0) with probability 1/5 and (1,2) with
probability 4/5. The expectation of both multiplicities is 8/5,
giving uniform probability 1/5 on each original output. A single
3-cycle alone is impossible with any preselected finite budget.
The mixed-cycle table has monodromy order 6 and is impossible in the
predetermined common-order model.

For a multi-input separation with PR resources alone, let A=(Z/2Z)^5
and choose normalized cells L_xy generating the coordinate
permutation action of S_5 on A (for example one row of adjacent
transpositions, with the reference row and column identity).
Theorem A gives an exact bounded crossed protocol. This monodromy
group is nonsolvable and its order is not a power of two; the
common-order criterion excludes even almost-sure finite stopping.

## 2. Actual abelian shift subprogram

We use the earlier exact common-order group-share construction for
an abelian alphabet A: for any function F:X' x Y' -> A, finite
independent mod-q resources produce outputs a,b with b-a=F(x,y).
The support statement is deterministic on every paired tape and a
uniform ordinary additive mask makes a uniform. The resource
condition is exactly q-smooth order of A.

For completeness, decompose the finite abelian group into cyclic
prime-power factors. A cyclic modulus d dividing q^k is simulated by
k mod-q resources: use the radix carry protocol, then reduce the
joint output modulo d. For a cell-specific desired shift c, the
resource inputs indicate the specified local inputs; apply the
homomorphism Z/dZ -> A carrying 1 to the required coordinate of c.
Independent resources for every cell and each coordinate add their
shares. Only the actual selected cell contributes a nonzero shift;
all other contributions cancel. An independent common uniform mask
makes the group-share output uniform without conditioning on any
resource output. Every batch is a finite predetermined
common-internal-order program and can use dummy queries after a halt.

The detailed literal compilation into locally stable finite
histories, including finite group extensions for the nonabelian
common-order result, is in the previously checked modules
SolvablePrograms, SyncProgramLaw, WholePrograms, ProgramCursor and
ProgramTapeBridge. The current proof uses only the abelian subroutine.

## 3. Crossed affine construction (Theorem A)

For a specified table L,t, allocate disjoint batches U,V. Within each,
use the subprogram of Section 2 to implement these two shifts:

* U, local input x on Alice's side and (y,v) on Bob's side:
  z - u = L_xy(v) + t_xy.
* V, local input (x,u) on Alice's side and y on Bob's side:
  v - w = -L_xy^{-1}(u).

Alice first executes her side of U (which needs only x), obtaining u.
Bob first executes his side of V (which needs only y), obtaining v.
They can then execute the other sides, using respectively (x,u) and
(y,v), obtaining w and z. Each batch has its own independent uniform
ordinary group mask added at BOTH ends; this does not change its
shift. The local masks are included in u and v before the late
inputs are chosen.

Here is the exact physical paired law. Write alpha for Alice's full
early U resource history and beta for Bob's full early V history.
The two histories are independent and uniform. For each fixed pair
of local batch inputs there is a bijective paired-history map,
obtained by the standard forward digit recursion in the common
internal order. Given alpha,beta and masks, the late V history is
the inverse V map applied to beta, with Alice's input (x,u);
the late U history is the forward U map applied to alpha, with
Bob's input (y,v). These are mathematical descriptions of the joint
law, not instructions requiring either participant to know the
other history. Each participant only receives its own late digits.
The maps from the pair of early histories to each full labelled
local transcript separately are bijections: for Alice retain alpha
and apply the inverse V map to beta, for Bob retain beta and apply
the U map to alpha. Thus this is the product of the actual independent
resource laws with the chosen local orders; no circular late input
or communication is hidden in the analytic description.

For every such tape the two support equations give

    w = v + L_xy^{-1} u,
    z = u + L_xy v + t_xy = L_xy w + t_xy.

For fixed early histories and fixed U mask, varying the independent
uniform V mask makes v, hence w, uniform on A. Therefore the output
pair (w,z) is exactly the required uniform permutation. There is no
success flag, rejected resource history, or stopping cost variation.

## 4. Affine envelope (Theorem B)

Let G be a finite group with its left regular action on its own
coordinates. Write q>=2 and R=Z/qZ. Consider the affine torsor

    B = {v:G -> R : sum_h v(h)=1}.

Subtract the unit mass at the identity to identify B with the
abelian group of zero-sum vectors A. The order of A is q^(|G|-1)
(the identity coordinate is determined by all others), so A is
q-smooth. The action of g permutes the coordinates by left
translation; on A it is an affine map, with linear part the same
coordinate permutation and a translation given by the shifted
identity mass.

If a subgroup H fixes v in B, v is constant along its H-orbits
(left regular action; right cosets Hh). Thus the sum-one identity
is

    1 = |H| * sum_{right cosets Hh} v(h)   in R.

In particular gcd(|H|,q)=1. If |G| divides a power of q, every H
whose order is coprime to q is trivial. Hence the G-action on B
is free. Choose one representative of each orbit; each vector
has a unique expression g.v0. Its chart c(b)=g has the exact
equivariance c(h.b)=h c(b).

Let the target's normalized monodromy group act on D by its
original permutations. Apply Theorem A to the affine action of the
table g_xy on B. This gives uniform a in B and b=g_xy.a. Independently
choose one ordinary shared uniform label o in D. The local outputs
are

    A_out = rho_x^{-1}(c(a).o),
    B_out = sigma_y^{-1}(c(b).o).

The chart relation and the gauge identity imply
B_out=T_xy(A_out), while conditional on a the uniform base label o
makes A_out exactly uniform on D. This gives the original target
table. No solvability assumption was used.

The same stabilizer calculation yields a mathematical sufficient
extension: for each transitive target G-orbit, if every subgroup
of order coprime to q fixes some label of that orbit, each affine
torsor orbit has an equivariant decoder into it. Its uniform
pushforward is uniform by transitivity. Mix output orbits with
weights proportional to their lengths. For finite solvable G and
q-smooth orbit size, Hall's theorem yields this fixed point
condition (a Hall complement in a point stabilizer is a Hall
complement of G; every q'-subgroup is conjugate into it). The
equivariant decoder itself is also formally checked; this more
general physical transitive/Hall corollary is a mathematical
consequence, not an independently assembled Lean endpoint in this
release. The strict actual envelope theorem is the full
q-smooth-group version stated above.

For comparison, in the common predetermined-order model, the
finite prefix transformations are triangular translations of
the q-valued coordinates. Their groups are iterated wreath
products of cyclic groups of order q, hence solvable with order supported
on the prime divisors of q. Gauge loops acting on an output orbit
are quotients of a finite prefix subgroup: fix a positive-measure
halting cylinder realizing a label, and use all prefix-kernel
words and their conjugates. The kernel fixes the entire orbit,
since applying the support equations along a loop gives its
prescribed label action. Finite union of exceptional null sets
for any given word cannot empty the original cylinder. Therefore
each orbit action satisfies the group condition, and their
product does too. Conversely, abelian shifts as in Section 2
and a solvable normal extension construction realize every
solvable q-smooth group-share table in a predetermined finite
common order. These exact claims are the earlier
CommonMonodromy.raw_common_order_exact_iff and
raw_common_order_bounded_iff included in the source closure.

## 5. General finite transcript pairing

For Theorem C we must NOT assume a common query order. Fix an
ordinary seed and n supplied binary resource labels. Any actual
deterministic local strategy is a finite binary decision tree:
each internal node specifies an unused label and a binary input,
and the two children correspond to its two possible output bits.
A terminal node specifies an output. Unused labels can be queried
with input zero after the actual output is fixed (or padded
analytically).

Let a in {0,1}^n be the complete labelled Alice tape. Her actual
tree determines every visited input; unvisited inputs are zero.
To find Bob's tape b, follow his own decision tree and set the
requested bit at label j to

    b_j = a_j XOR (Alice_input_j AND Bob_input_j).

The Alice input vector is now fixed. At each Bob node the requested
label and Bob input are already determined from his own prior bits.
No label is repeated. This constructs the unique consistent b.
Conversely, given b, calculate Bob's input vector, and recursively
recover a through Alice's tree. These are inverse bijections for
every external input pair. In the complete labelled joint law
each consistent tape pair has probability 2^(-n), the product
of n raw independent-resource factors; all other pairs have
probability zero. In particular each local complete tape is uniform.
This argument also covers different or output-dependent local
orders. The formal RawProtocol and rawPair are this literal model.

## 6. Necessity of the cycle gcd (Theorem C)

After the harmless local gauge relabeling, the normalized table is
identity outside (1,1), where it is pi. Exact forbidden zero cells
mean that almost every fixed ordinary seed observes the support
equations on EVERY tape for all four input pairs. Indeed each
deterministic cell is nonnegative, and its integral is zero for
each forbidden cell; there are only finitely many cells. A single
violating tape has strictly positive probability 2^(-n), so none
can remain on a good seed.

Fix such a seed, with its own preselected finite budget n. Since
the paired tape maps of Section 5 are bijections, count the
number of raw tapes giving each local output. The three identity
cells outside 11 identify all four marginal count vectors.
The 11 cell requires that this common integer vector be invariant
under pi. Consequently it is constant, say c_i>=0, on cycle i.
Its total is the number of raw tapes:

    sum_i d_i c_i = 2^n.

Thus gcd(d_i) divides a power of 2, equivalently it is itself a
power of 2. This uses no bound uniform in the seed. It is valid
for every ordinary probability space as long as the finitely
many cell functions are integrable. Arbitrary private coins can
be pre-sampled and included in the ordinary seed. It does not
constrain a protocol whose resource count grows in response to
resource outcomes, since a fixed resource-independent seed
does not fix a finite total tape in that model.

## 7. Uniform cycle multiplicities from a finite seed

Assume g=gcd(d_i) is a power of 2. Bezout gives integers z_i and
a power N=2^n with sum_i d_i z_i=N. Doubling every z_i and N
preserves the identity. Increase n until N>=S^2, where
S=sum_i d_i=|D|. We need finitely many nonnegative INTEGER vectors
c(k), each with weighted total N, whose means are all N/S.

Choose any anchor cycle j and K=S d_j. For k=0,...,K-1 define,
for i != j,

    a_i = N-S z_i,
    v_i(k) = floor(a_i/K) + 1[k < a_i mod K],
    c_i(k) = z_i + d_j v_i(k),

and set

    c_j(k) = z_j - sum_{i != j} d_i v_i(k).

Euclidean division is valid also for negative a_i. Exactly
sum_k v_i(k)=a_i, and |K v_i(k)-a_i|<=K. By construction
sum_i d_i c_i(k)=N for every k, and for i != j

    |c_i(k)-N/S| <= d_j.

The weighted identity then gives |c_j(k)-N/S|<=sum_{i!=j}d_i<=S.
Since N/S>=S, all c_i(k) are nonnegative. For the uniform seed k
the exact means for i != j equal N/S; the weighted identity
forces the same at j. In fact sum_k c_i(k)=d_j N for every i.
This provides the exact ordinary finite mixture, avoiding any
limiting approximation or real cancellation assumption. The
bound on n here is deliberately nonoptimal.

## 8. Implement every multiplicity vector by actual raw local trees

For a fixed feasible vector c_i arrange c_i copies of a block of
length d_i consecutively in an N=2^n vertex binary reflected
Gray path. Each block is assigned its particular actual target
cycle. Delete the edges between adjacent blocks. Color path
edges by the parity of their original absolute lower endpoint:
color 0 and 1 alternate. Let t_x be the matching involution
of retained edges of color x, fixing every unmatched vertex.

### Actual local machine for a chosen matching color

Let P_m be the full reflected path on m-bit words, beginning
with P_0 containing the empty word. P_(m+1) is P_m with 0
appended in forward order, followed by P_m with 1 appended in
reverse order. Every old edge retains its color when lifted:
an old lower index i becomes i or 2^(m+1)-2-i. The only new
edge joins the two copies of the last old vertex, with lower
index 2^m-1. It differs in only the new appended bit.

For a given x, Alice maintains either a known residual vertex
having no incident full-path color-x edge, or an adjacent
color-x pair whose single differing label has not yet been
queried. In the known state, if the new middle join does not
supply its matching edge, query the fresh bit with input zero
and move to the appropriate lifted known vertex. If it does
supply that edge, delay the fresh bit and keep both possible
vertices. In the pending pair state, query each subsequent new
bit with input zero and lift the two candidates, reversing
their orientation on a returned one. Their edge remains adjacent
and retains color x. At depth n resolve the sole pending bit,
if any, with input one if the corresponding edge is retained
inside a block and zero otherwise. The pending edge identity
and its retention are known before the bit is requested. Every
actual label is queried exactly once; the final vertex is the
rank of Alice's actual raw word. The only possibly nonzero
input is this matching bit. All local choices are functions of
previous LOCAL returns. The earlier delayed Gray machine is
compiled literally into a finite branching tree and the
no-repeated-label property is proved for every branch.

Bob queries the n labels in ascending order, always entering y.
For y=0 his raw word equals Alice's. For y=1 it is exactly her
kept matching mate t_x, since the sole chosen edge changes just
the delayed bit. No remote output is needed to determine a
local query.

### Readout

For a block of length d with even starting index, label the
relative positions 0,...,d-1 with the cycle coordinates

    ell(0)=0,
    ell(2h-1)=h,
    ell(2h)=d-h  (h>0),

reduced modulo d. Walking through alternating matchings gives
ell(t_0 t_1(i))=ell(i)+1 mod d. For an odd starting index the
matchings exchange colors, so negate the labels. A singleton
block has the unique cycle coordinate. These formulas are a
bijection to the d coordinates, and displacement around the
actual chosen cycle reads an original label L(i) in D. In
particular L(t_0 t_1(i))=pi L(i) on every block.

Alice outputs L(i) for her own rank i. Bob outputs L(j) if y=0
and L(t_0 j) if y=1 for his own rank j. The three identity cells
agree (use t_0^2=1 at x=0,y=1); at 11 the result is
L(t_0 t_1 i)=pi L(i). This is precisely the normalized
permutation law on every actual tape. A cycle-i label occurs
once per interval assigned to its cycle, so its marginal mass
is exactly c_i/N. The actual paired transcript law, rather
than a free abstract matching assumption, gives the full
joint probabilities. Section 7 averages these masses to 1/S.
Finally invert the local gauge on the two terminal labels to
obtain the original T table. This proves the sufficiency and
completes the classification.

## 9. Relation to earlier results and scope

* Barrett, Linden, Massar, Pironio, Popescu, Roberts, *Non-local
  correlations as an information theoretic resource*, PRA 71,
  022101 (2005), arXiv:quant-ph/0404097,
  DOI 10.1103/PhysRevA.71.022101. Their two-input extremal
  classification and exact radix multiplication/division
  protocols are prior. A single-cycle modular target is a
  special case of Theorem C. The new cycle-gcd theorem concerns
  arbitrary uniform permutation tables, often nonextremal, and
  uses correlated cycle multiplicities.
* Dupuis, Gisin, Hassidim, Methot, Pilpel, *No nonlocal box is
  universal*, arXiv:quant-ph/0701142v2,
  DOI 10.1063/1.2767538 (2007). Their modular-prime and
  finite-resource nonuniversality obstructions are prior. The
  present necessity extends the elementary integer count logic
  to arbitrary cycle supports and proves the matching constructive
  sufficiency; no general first nonuniversality claim.
* Forster and Wolf, *Bipartite Units of Non-Locality*, PRA 84
  042112 (2011), arXiv:0808.0651v4, DOI 10.1103/PhysRevA.84.042112.
  Their permutation-table lift and asymptotic universal simulation
  are prior; they expressly allowed distinct adaptive index orders.
  The present results concern exact fixed finite simulation for
  particular support classes, not a new approximation-only
  universality claim.
* Bodor, Kalman, Koniorczyk, *Error-free interconversion of
  nonlocal boxes*, PRA 106, 012223 (2022), arXiv:2201.09554v2,
  DOI 10.1103/PhysRevA.106.012223. Their crossed-order
  finite-expected simulation of two-input extremal modular boxes
  is prior, and their Section IV asked about same-order conversion
  and useful output-dependent query orders. The prior companion
  answers the predetermined common-order model; their
  interpretation of crossed order is distinct from the one-sided
  adaptive Gray protocols developed here. Their unbounded
  history-dependent repetition is not barred by Theorem C.
* The earlier grouped nonlocality theorem (finite resources versus
  finite-expected PR universality), optimal modular-cost theorem,
  and exact common-order monodromy theorem are companion results
  of this research project, not independent external sources.
  The present result completes a structural crossed extension
  and a true all-finite-output two-input iff; it does not
  classify arbitrary crossed permutation tables with more than
  two inputs, settle the two-PR pure-qubit question of Gisin, or
  claim that PR boxes are actual quantum correlations.

Targeted primary-source searches through 4 December 2026 for
exact finite PR simulation, permutation support cycles, cycle
gcd criterion, affine crossed boxes, and common-order dynamics
found the prior papers above but no identical general
crossed-analytic envelope or arbitrary-cycle gcd criterion.
This is a bounded literature review, not a guarantee of priority.

## 10. Formal scope and replay

The strict main endpoints in the source closure are:

* CrossedAffine.affine_finite_crossed: literal two-batch compiled
  local modular circuit, exact rational finite law for arbitrary
  finite additive group with q-smooth order and L,t.
* CrossedAffine.smooth_group_crossed and
  normalized_smooth_group_crossed: actual local readout of that
  circuit for the group action/envelope and original gauge.
* FixedPermutation.finite_two_input_exact_iff: arbitrary finite
  original four permutation table, literal finite labelled
  Boolean local trees with arbitrary local orders, exact paired
  tape probability, finite ordinary mixture iff orbit-length gcd
  is a power of two.
* FixedPermutation.arbitrary_seed_finite_necessary and
  exact_arbitrary_seed_requires_dyadic_gcd: arbitrary normalized
  ordinary probability space, integrable cell probabilities and
  seed-dependent finite preselected budget, same necessary gcd
  using only support zeros.
* CommonMonodromy.raw_common_order_exact_iff and
  raw_common_order_bounded_iff (prior companion, included).
* OptimalModPR.optimal_exact_modular_conversion and the ordinary
  arbitrary-seed lower endpoints (prior companion, included).

No theorem uses a stand-in for the actual local query model.
The source-only closure contains earlier private research modules
needed for literal compilation, plus the new proofs in
AffineCrossed/Envelope/Readout, FixedGray, CycleBlocks/Orbits/
Readout, BinaryRaw, CycleNecessity, FixedScript/Protocol,
CycleCounts/GCD/Solve/OrdinarySeed. A source order and independently
recorded fresh strict replay log are part of the portable release.
The three standard Lean axioms propext, Classical.choice,
Quot.sound are used; no admitted propositions or oracle axioms.
The affine fixed-point/Hall extension of Section 4 and historical
priority statements remain mathematical prose with the explicit
scope above.

## AI assistance

The statements, proof search, formalization, and exposition were
developed with substantial OpenAI Codex assistance under Jaime
Nistal's research project, including independent adversarial
mathematical and raw statement/model audits. The human author is
responsible for the claims and must independently review any
external submission.
