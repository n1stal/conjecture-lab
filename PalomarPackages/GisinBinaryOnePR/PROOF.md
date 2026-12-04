# Exactly which pure bipartite states admit one-PR simulation of binary measurements?
**Private mathematical continuation of the Gisin notebook, December 4, 2026.**
This is the expanded mathematically audited classification for binary measurements, not a new claim about arbitrary numbers of outputs on qutrits. The finite integer certificate and both complete negative clauses have passed strict Lean and a fresh isolated 23-module source replay. The known positive cases are credited. See the accompanying paper and verification receipt.

## Main statement

Let \(|\psi\rangle\) be any finite-dimensional pure bipartite quantum
state, with arbitrary local ambient dimensions. All pairs of local
binary projective-measurement probabilities for this state can be
simulated exactly by input-independent shared randomness, arbitrary
local stochastic processing, and at most one independent binary PR
box, with no communication or postselection, **if and only if**
one of the following holds:
1. the Schmidt rank is one;
2. the Schmidt rank is two and the two nonzero Schmidt coefficients
   are equal.

Equivalently, the maximal entanglement of a two-level pair is the
only nonproduct pure state admitting a one-PR simulation of every
binary measurement. The same classification holds if arbitrary
local binary-outcome POVMs are allowed.

We prove the negative statement by finite measurement scenarios
for each state. If any two nonzero Schmidt coefficients are
unequal, use the strict qubit Hardy-grid witness already proved
in the companion. For equal Schmidt coefficients of rank at
least three, a different argument uses synchrony, orthogonality,
and a finite half-integral frame obstruction.

### Exact prior credit and scope

- Nicolas Gisin, quant-ph/0702021v2 (2007), §III.3, Q2 asks the
  all-partially-entangled *qubit* lower. The companion strict
  result addresses precisely that original question.
- N. Brunner, N. Gisin, V. Scarani, quant-ph/0412109v5,
  New J. Phys. 7, 88 (2005), prove one PR insufficient for
  a substantial range of partial qubit entanglement.
- N. Cerf, N. Gisin, S. Massar, S. Popescu, PRL 94, 220403 (2005),
  prove one PR suffices for the maximally entangled qubit.
- T. Vértesi and E. Bene, arXiv:0904.1390v2, PRA 80, 062316 (2009),
  prove one bit of communication insufficient for binary
  correlations of a maximally entangled four-dimensional pair,
  which already implies a one-PR lower in that case.
- **Ravishankar Ramanathan**, arXiv:2402.09186v2, npj Quantum
  Information 10, 99 (2024), proves the generalised
  Kochen--Specker theorem, including finite sets of rays admitting
  no \(\{0,1/2,1\}\) frame assignment satisfying exclusivity and
  completeness. Its Appendix D constructs a maximally entangled
  qutrit pseudo-telepathy game with **three-output basis
  measurements** that no single PR-type resource can win.
  Accordingly neither generalised KS noncolorability nor a
  general arbitrary-output qutrit one-PR obstruction is new here.
  Our distinct ingredient is a **binary rank-one measurement**
  reduction using the one-PR synchronous orthogonality triangle
  lemma below, together with an independently found small
  rational finite certificate and the unequal-Schmidt-block
  reduction.
- Gleason's theorem also gives existence of a finite
  half-integral frame obstruction by compactness, as already
  discussed by Ramanathan. The explicit certificate avoids any
  reliance on its formalization.
- Bounded primary-source search December 4 found the above
  prior results but no matching whole-pure binary-only
  classification. This is not an exhaustive priority claim,
  and we do not claim the smallest KS certificate.

## 1. Reduction to Schmidt coordinates and positive cases

Write \(|\psi\rangle=\sum_{i=1}^{d}\sqrt{p_i}|i i\rangle\)
in local Schmidt bases, \(p_i>0,\ \sum p_i=1\).
The integer \(d\) is its Schmidt rank, not the ambient dimension.
Local changes of basis can be absorbed into the measurement
directions.

If \(d=1\), the Born probabilities factor and independent
local sampling is sufficient.

If \(d=2\) and \(p_1=p_2=1/2\), the known Cerf--Gisin--Massar--
Popescu protocol simulates all projective directions. Compression
of any binary projective measurement from the ambient space
to the local two-dimensional support gives a pair of positive
effects \(E,I-E\), \(0\le E\le I\), on that support. Such a binary
POVM is simulated by the spectral projective measurement of
\(E\), followed by local randomized output: on its eigenvector
of eigenvalue \(\lambda\), report yes with probability \(\lambda\).
The same argument covers all local binary POVMs, not just
ambient projective compression. No additional resource or
communication is used. Thus both classes in the statement
indeed satisfy the property.

## 2. Any unequal nonzero Schmidt coefficients: lift the Hardy grid

Take \(p_i>p_j>0\), put \(w=p_i+p_j\) and
\(q=\sqrt{p_j/p_i}\in(0,1)\). On the shared two-dimensional
Schmidt subspaces indexed by \(i,j\), the normalized pure
component is the actual qubit state
\[
(|00\rangle+q|11\rangle)/\sqrt{1+q^2}.
\]

Recall the exact finite scenario of the companion PROOF.md.
It has rows \(-N,\ldots,N\) for positive even \(N\), columns
\(0,\ldots,J-1\), Alice on even rows and Bob on odd rows,
with two Bob pole settings \(\pm z\). Upward edges between
successive rows include the same column and both diagonals
between neighboring columns. End edges connect south/north
rows to the two poles. The endpoint column is the output
reversal of the reflected initial column: \((i,J-1)\) is
the reversal of \((-i,0)\) and the south pole is the reversal
of the north pole. Only the representative actual inputs
are requested; their reversed copies are not extra independent
measurements. Let \(B\) be the sum of upward directed
probabilities (lower plus, upper minus), plus the ordinary
mismatch probabilities on the end edges. The companion
proves for every one-PR behavior
\[
 P(B_z=-)\le 2 B.
\]
For the actual partial qubit, \(P(B_z=-)=q^2/(1+q^2)>0\)
and there are finite choices of \(J,N\) with strictly
\(2B<P(B_z=-)\).

Now use binary block-diagonal projective measurements of
the original state: on the selected two-dimensional support
use exactly those qubit measurements; on every other Schmidt
basis vector output a common fixed sign depending on the
row, minus below row zero and plus above row zero. On row
zero choose any signs for the columns with the two endpoint
column signs opposite. At the north pole the sign is plus,
and at its reversed copy it is minus. All such assignments
respect the required local output reversal identification.
Any dimensions outside the Schmidt support may be assigned
arbitrarily without affecting the probabilities.

The original state's probability table for these projectors
is the convex mixture of weight \(w\) of the actual qubit
table and weight \(1-w\) of this deterministic extra-block
table. Indeed the diagonal block projectors kill every
interference term between the selected Schmidt pair and the
other coefficients, and between distinct deterministic
one-dimensional blocks. On each other block both parties
use the same prescribed signs.

The deterministic extra-block table contributes zero to every
term in \(B\): all upward row signs are nondecreasing,
including the transition through row zero regardless of the
column, and the end signs match their poles. It contributes
zero to \(P(B_z=-)\). Thus for the full pure state
\[
 B_{\rm full}=w B_{\rm qubit},\qquad
 P_{\rm full}(B_z=-)=w\,q^2/(1+q^2)=p_j.
\]
Multiplying the strict qubit violation by \(w>0\) gives a
violation for the original state. There is no projection
postselection, conditioning on a block, or change to the
simulator's resources; these are ordinary actual binary
projective measurements on the original pure state and an
unconditional Bell expression.

This proves one PR insufficient for all pure states having
two unequal positive coefficients, in every Schmidt rank.
It remains only to exclude uniform coefficients with
\(d\ge3\).

## 3. A one-PR synchronous orthogonality triangle lemma

Fix any finite collection of real projective rays in
\(\mathbb R^d\), considered also as rays of \(\mathbb C^d\).
At each ray \(v\) Alice uses the binary tests yes/no for
the rank-one projector
\[
 \Pi_v=\frac{v v^{T}}{v^{T}v},
\]
and Bob uses the same (complex-conjugate) projector.
For \(|\Phi_d\rangle=d^{-1/2}\sum_i|ii\rangle\) these are
actual binary projective measurements. Their joint yes
probability is
\[
 P(\mathrm{yes},\mathrm{yes}|v,u)
 =\frac{1}{d}\frac{(v^T u)^2}{(v^Tv)(u^Tu)}.
\]
Every marginal yes probability is \(1/d\). In particular
there is perfect equality of Alice and Bob at identical
rays (synchrony), and for two orthogonal rays the joint
yes event has probability zero in both orders.

Condition all input-independent shared/private coins of a
one-PR wiring, leaving only the one fair PR output. On
finite settings this produces deterministic local query and
output maps (and a mixture of finitely many such tables
suffices). The query at an Alice setting is a bit \(f_v\)
and at a Bob setting a bit \(g_v\); their output maps of
the received PR bit are constant zero, constant one, or
active, the latter a bit XORed with a local sign bit.
The conditional marginal yes probability lies in
\(\{0,1/2,1\}\).

Suppose the deterministic table satisfies all the quantum
synchrony and orthogonality zero events on the finite rays.
Synchrony at a ray \(v\) makes the two conditional
marginals identical; denote the common value \(m(v)\).
If \(m(v)=1\), any orthogonal ray \(u\) must have
\(m(u)=0\), since Alice's yes outcome at \(v\) is
deterministic and joint yes with Bob at \(u\) is forbidden.

For an active ray \(v\), the two output maps of the PR bits
are \(U\oplus s_v\), \(V\oplus t_v\). All bits in this
paragraph are modulo two, with yes coded as one.
Synchrony gives
\[
 t_v=s_v\oplus f_v g_v .
\]
If two orthogonal rays \(v,u\) are both active, the joint
yes zero with two half marginals implies perfect output
inequality (the only possibilities are yes/no and no/yes).
From the PR parity \(U\oplus V=f_v g_u\), this becomes
\[
 s_v\oplus s_u\oplus(f_v\oplus f_u)g_u=1 .
\]
The opposite order gives the same with \(g_v\). Therefore
\[
 (f_v\oplus f_u)(g_v\oplus g_u)=0.                         \tag{1}
\]

There cannot be three pairwise orthogonal active rays.
If their three query pairs obey (1), they all share
either the Alice input bit or the Bob input bit.
Indeed if any two Alice bits differ, their Bob bits
must agree. A third with different Bob bit would have
to agree with both different Alice bits by (1),
impossible. If no two Alice bits differ, they are all
equal. In the common-Alice-bit case the preceding
inequality equations require all three sign bits to
be pairwise opposite, impossible for bits. In the
common-Bob-bit case replace each sign \(s_v\) by
\(s_v\oplus f_v g\) and obtain exactly the same
pairwise-opposite contradiction.

We have proved the useful general bound:
for **any set of mutually orthogonal rays** in a
deterministic synchronous one-PR table respecting their
joint-yes zeros, the sum of their common marginal yes
probabilities is at most \(1\). Either one is deterministic
yes and the others zero, or at most two are active.

Now suppose a mixture of these deterministic wirings
simulates the actual maximally entangled table exactly.
Nonnegativity implies every component of positive weight
satisfies each of the finite zero constraints. For every
included complete basis of \(d\) rays, the preceding bound
holds for each component while the quantum sum equals \(1\).
A convex average of numbers at most \(1\) can equal \(1\)
only when all components of positive weight attain \(1\).
Thus every positive-weight component would determine
weights
\[
 w(v):=2m(v)\in\{0,1,2\}
\]
with \(w(v)+w(u)\le2\) on every included orthogonal pair,
and \(\sum_{v\in C} w(v)=2\) on every included complete
basis \(C\).

This is where the binary-only reduction differs from
Ramanathan's three-output pseudo-telepathy construction:
completeness here is not assumed as part of a multi-output
measurement. It is **forced by the one-PR active triangle
constraint and saturation of the sum of the separate
binary marginals**.

## 4. Exact finite half-integral frame obstruction in dimension three

The attached file half-frame-certificate.json is an explicit
rational-ray certificate. All rays have primitive integer
coordinates of absolute value at most \(5\), with first
nonzero coordinate positive (so opposite representatives
are not duplicated). No numerical tolerances are present.
Every listed pair or triple has exactly zero integer dot
products between distinct members. Every triple of nonzero
pairwise orthogonal rays in dimension three is a complete
projective basis. The normalization to unit vectors is
immaterial for orthogonality and for the physical formula
above.

Here is the full rule used by the certificate replay.
For unknown integer weights \(w_i\in\{0,1,2\}\) maintain
lower and upper bounds \(L_i,U_i\), initialized \(0,2\).
A pair row means \(\sum_{i\in E}w_i\le2\); a triple row
means \(\sum_{i\in E}w_i=2\). Each row implies, for
every \(j\in E\),
\[
 U'_j=\min(U_j,2-\!\!\sum_{i\in E\setminus\{j\}}\!L_i),
 \qquad
 L'_j=
 \begin{cases}
 \max(L_j,2-\!\!\sum_{i\in E\setminus\{j\}}\!U_i),&
                        \text{triple},\\
 L_j,&\text{pair}.
 \end{cases}
\]
These simultaneous changes are logically valid for every
feasible assignment. A leaf is a contradiction \(L_j>U_j\)
for some variable. A branch enumerates **all** remaining
integer values of a selected variable and applies its
subcertificate at each value, with that variable pinned.

The two pinned cases are exhaustive up to cyclic coordinate
permutation, because the weights of the three standard
coordinate axes sum to two:
- case 1: \(w(e_1)=2\) (others necessarily zero);
- case 2: \(w(e_1)=w(e_2)=1\) (the other necessarily zero).

The first certificate uses 57 rays and 48 row constraints,
with 14 tree nodes and 227 exact bound updates. The second
uses 94 rays and 91 row constraints, with 33 tree nodes
and 1080 updates. The verifier checks the pins, every
geometric orthogonality, every bound-modification step,
and that each split includes every remaining integer
value. Every terminal node has an actual contradiction.
No SAT/LP solver is part of the verification, and all
operations are elementary exact integer arithmetic.

Taking the union of both ray sets and their three cyclic
coordinate permutations gives exactly **169 distinct
rational projective rays**, with 106 distinct listed
orthogonal triples and 108 distinct listed pairs. This
union contains the standard coordinate basis. Thus any
assignment obeying all the included pair and triple
relations would restrict via a coordinate permutation
to one of the two certified impossible assignments.
There is no such assignment.

The Python standard-library independent replay is
verify_half_frame.py and takes well under a second:

    basis_weight_two PASS {rays:57,constraints:48,nodes:14,steps:227}
    basis_two_ones PASS {rays:94,constraints:91,nodes:33,steps:1080}
    PASS: 169 rational projective rays, 106 orthogonal triples, 108 orthogonal pairs

SHA-256 of half-frame-certificate.json:
e0c85228b21776aa59fc063008fcf4821838872e771cf33aec0cc9e58e0c9934
SHA-256 of verify_half_frame.py:
28fe590dbceceb0012753f3578d172aaeee26751376b0db9b342311345015d66

### Certificate consequence for every \(d\ge3\)

For each three-element subset of the \(d\) coordinate
axes, place a copy of the entire 169-ray witness in their
three-dimensional real span. Include the standard coordinate basis and all of the finitely many resulting binary ray measurements, identifying identical rays across embedded copies. For each embedded
orthogonal triple, complete it to a \(d\)-element
basis by adding the fixed coordinate axes outside that
three-dimensional subspace. Include the needed
orthogonality zero constraints. These are all genuine
rank-one projective measurements of \(|\Phi_d\rangle\)
with binary reported outcomes.

If a one-PR simulation were exact, Section 3 supplies a
deterministic table and integer weights on all these
rays, with total two on every such complete basis.
In particular the standard coordinate axes have total
two, so at most two of them have positive weight.
Choose any three-coordinate subset containing every
such positive axis; it exists since \(d\ge3\).
All outside axes have weight zero. Completing each
witness triple by those outside axes then forces
its triple sum to be exactly two. Its listed pairs
also obey the required inequalities. This gives
a forbidden assignment on the embedded 169-ray
certificate, contradiction.

This is a finite-dimensional all-\(d\) result using
the same literal rank-one binary test construction,
not a separate proof for chosen sizes or an asymptotic
numerical search. Together with Section 2 it completes
the negative cases of the main classification.

## 5. Scope and remaining tasks

The theorem concerns all pairs of binary projective
measurements on each fixed *pure* bipartite state, with
one PR and arbitrary shared randomness/local stochastic
maps. It neither classifies arbitrary mixed states
nor rules out two PR boxes for every partially
entangled qubit state. In particular Gisin Q3 remains
open. The proof of the positive cases does not imply
a simulation for arbitrary multi-outcome POVMs.

The generalized KS theorem and the arbitrary-output
qutrit obstruction are prior credited results.
The new binary reduction is the one-PR triangle lemma,
and the explicit small integer certificate provides a
fully reproducible finite binary witness without
relying on the formalization of Gleason.

Both independent mathematical audits and independent raw semantic review passed. The actual binary Born tables, transcript/triangle lemma, frame-bound certificate, every-rank embedding, and unequal-block Hardy extension have passed strict Lean and an isolated 23-module replay. The known positive cases are prior credited; no new singlet-protocol formalization or unrestricted two-PR claim.
