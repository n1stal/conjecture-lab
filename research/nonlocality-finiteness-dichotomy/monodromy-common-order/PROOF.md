# Exact common-order simulation of finite permutation boxes: a solvable-monodromy classification

Jaime Nistal, Conjecture Lab, 4 December 2026. AI-assisted research.
Private grouped companion to the nonlocality finiteness and optimal
modular-conversion results. **Complete mathematical proof, independent conceptual and literal
model audit, and fresh isolated 22-module strict Lean replay.
No external submission or absolute priority claim.**

## Statement and model

Fix finite nonempty alphabets \(X,Y,D\), a table of permutations
\(\pi_{xy}\in\operatorname{Sym}(D)\), and integer \(q\ge2\). The uniform
permutation box has entries
\[
 P(a,b\mid x,y)=|D|^{-1}\mathbf 1_{b=\pi_{xy}(a)}.
\]
The resources are independent copies of the standard mod-\(q\) box:
binary local inputs \(u,v\), and uniform digits \(\alpha,\beta\in\mathbb
Z_q\) satisfying \(\beta=\alpha+uv\). The parties share a predetermined
definite common order of resource labels. Each chooses its input at a
label from local previous answers and its external input; no
communication. Arbitrary ordinary shared/private tapes and
history-dependent almost-sure finite stopping are allowed. A local
halt can be padded with dummy queries for probability calculations;
its output remains fixed.

Choose references \(x_0,y_0\). Relabel Alice's local outputs by
\(\rho_x=\pi_{x_0y_0}^{-1}\pi_{xy_0}\), Bob's by
\(\sigma_y=\pi_{x_0y}^{-1}\), giving an equivalent normalized table
\[
 g_{xy}=\pi_{x_0y}^{-1}\pi_{xy}\pi_{xy_0}^{-1}\pi_{x_0y_0}.
\]
Its references satisfy \(g_{x_0y}=g_{xy_0}=1\). Let
\(G=\langle g_{xy}:x\in X,y\in Y\rangle\le\operatorname{Sym}(D)\).

**Theorem.** The following are equivalent.

1. The given permutation box has an exact common-definite-order
   simulation from mod-\(q\) resources with ordinary random tapes and
   arbitrary almost-sure stopping time.
2. \(G\) is solvable and \(|G|\mid q^k\) for some finite integer \(k\).
   Equivalently, \(G\) is solvable and every prime dividing its order
   divides \(q\).
3. It already has an exact simulation using a finite deterministic
   common-order resource program together with a single independent
   uniform shared base label in \(D\).

The equivalence is all finite permutation tables and all homogeneous
resource sizes \(q\), not a fixed target dimension. It does not assert a
classification of all non-permutation NS tables, or all adaptive
output-dependent common partial orders. For heterogeneous resource
sizes the obvious necessary group condition remains, but the sufficient
prime-support statement needs multiplicity/order conditions and is not
claimed here.

## Necessity: genuine local history loops

For a fixed ordinary seed, Alice's complete length-\(n\) local history
is uniform in \((\mathbb Z_q)^n\), and Bob's corresponding history is
the recursive map
\[
 T_{xy}(\alpha)_j=\alpha_j+
 f_j(x,\alpha_{<j})h_j(y,T_{xy}(\alpha)_{<j}).
\]
This is the actual local causal wiring, not an arbitrary assumed
permutation. Each finite prefix is an invertible triangular
translation: recover \(\alpha_j\) recursively from the earlier
coordinates and the given \(\beta_j\). The maps are compatible under
taking prefixes. At level \(n\) they lie in the group \(W_n\) of
triangular translations
\[
 (\alpha_0,\ldots,\alpha_{n-1})\longmapsto
 (\alpha_0+c_0,\ldots,\alpha_{n-1}+c_{n-1}(\alpha_{<n-1})).
\]
Composition and inversion preserve this form. Projection
\(W_{n+1}\to W_n\) is a homomorphism with abelian kernel consisting of
last-digit translation functions. Thus \(W_n\) is solvable by induction;
its exact order is \(q^{1+q+\cdots+q^{n-1}}\), obtained by choosing
the translation value at every node of the rooted prefix tree.

For almost every ordinary seed all finite jointly halted illegal
support events are absent, since a single length-\(n\) cell has
conditional mass \(q^{-n}>0\) and is nonnegative in the mixture. Also
for almost every seed every finite local prefix at every setting has
a halting extension. Indeed, if an entire fixed prefix cylinder had no
halting extension on a positive-measure set of seeds, its positive
uniform mass would contradict almost-sure stopping. These conclusions
hold simultaneously because the settings, outputs and all finite
prefixes form countable sets. For any desired base Alice label
\(a\in D\), the exact target assigns positive probability to that
label at \(x_0\); hence some good seed admits a finite halted base
prefix \(s\) of length \(n\) with output \(a\). The seed may depend on
\(a\).

Use the normalized table. The four-context loop
\[
 U_{xy}=T_{x_0y}^{-1}T_{xy}T_{xy_0}^{-1}T_{x_0y_0}
\]
maps base Alice histories to base Alice histories. Perfect support
and the three normalized identities imply
\[
 A_{x_0}(U_{xy}\alpha)=g_{xy}(A_{x_0}(\alpha))
\]
whenever the five relevant local output histories have all halted.
One need not define an output function at exceptional infinite
nonhalting tapes. For any finite prefix with both endpoints already
halted, extend the prefix until all intermediate contexts have
halted. This is possible: a persistent dense halting predicate stays
dense under pullback by a compatible invertible prefix map, and a
finite intersection of such predicates is dense (successively extend).
Then stable stopping preserves the endpoint outputs and the displayed
identity follows from the four support relations. The same argument
shows compatibility under inverse and composition of loops.

Let \(F\) be the free group on the finitely many table generators.
It acts on resource histories via the compatible \(U_{xy}\), and on
\(D\) via \(g_{xy}\). Write \(H_n\le W_n\) for the image on length-\(n\)
histories. If a word \(w\in F\) is trivial in \(H_n\), apply the above
finite dense-extension argument starting with the halted prefix \(s\).
The final history still has prefix \(s\), so the resulting target
permutation fixes \(a\).

More is true: for every \(h\in F\), the conjugate \(h^{-1}wh\) is
also trivial in \(H_n\), hence fixes \(a\). Thus the target permutation
of \(w\) fixes every element of the orbit \(O=G a\). The kernel of the
length-\(n\) history representation is contained in the kernel of its
action on \(O\). Therefore \(G|_O\), the faithful orbit action group,
is a quotient of \(H_n\), so it is solvable and its order divides a
power of \(q\).

The argument applies to every orbit, because all labels occur in the
exact target mixture. The whole \(G\) embeds faithfully into the finite
product of the orbit action quotients; a subgroup of a finite product
of solvable q-prime groups is again solvable, with order dividing a
q-power. This proves condition 2. Notice that the proof never requires
a uniform stopping bound or an ordinary seed carrying all orbits.

## Sufficiency: local group-share multiplication programs

A stronger construction suffices. Let \(K\) be any finite solvable
group of order dividing a power of \(q\). For every finite table
\(f:X\times Y\to K\), there is a deterministic finite common-order
mod-\(q\) protocol whose local group outputs \(A_K,B_K\) satisfy
\[
 B_K=f(x,y)A_K
\]
on every resource history. They need not yet be uniform. All
following blocks use one fixed global increasing resource sequence;
their local inputs can depend on locally stored outputs of previous
blocks.

### Abelian case

Choose \(k\) with \(|K|\mid q^k\). Radix carry (the prior standard
modular construction of Barrett et al. 2005, also described in
Bodor et al. 2022) gives one exact mod-\(q^k\) box from \(k\)
mod-\(q\) boxes in common fixed order. For each input cell
\((x',y')\), use a fresh such block with binary inputs
\(\mathbf1_{x=x'},\mathbf1_{y=y'}\). Let \(c=f(x',y')\).
Convert its outputs \(u,v\) to \(c^u,c^v\). Because \(\operatorname{ord}c\)
divides \(|K|\mid q^k\), the modular wrap causes no error:
the ratio is \(c\) precisely for that cell, otherwise identity.

Multiply the local outputs over all cells. Abelian commutativity
allows all factors to combine; exactly one cell contributes
\(f(x,y)\). This is a literal finite common-order local program
with the required relation.

### Extension and derived-series induction

Assume \(N\triangleleft K\) is abelian and the construction is known
for the quotient \(Q=K/N\). Obtain local quotient shares \(a,b\) with
\(b=\bar f(x,y)a\). Choose any fixed section \(s:Q\to K\).
The kernel residual table
\[
 h(x,a;y,b)=s(b)^{-1}f(x,y)s(a)
\]
belongs to \(N\) on every actually possible quotient pair; define its
value arbitrarily (e.g. identity) elsewhere. It is a finite table
whose enlarged external inputs \((x,a)\) and \((y,b)\) are local.
Use the abelian construction on fresh blocks to obtain \(u,v\in N\)
with \(v=h(x,a;y,b)u\). Now set
\[
 A_K=s(a)u,\qquad B_K=s(b)v.
\]
Direct multiplication gives \(B_K=f(x,y)A_K\). This introduces
no communication, and all resource blocks remain in the same
predetermined global order.

Induct on a terminating derived series: if
\(K^{(\ell+1)}=1\), take \(N=K^{(\ell)}\), normal abelian; the quotient
has derived length at most \(\ell\). The trivial group is the
zero-resource base. Subgroup and quotient orders both divide
\(|K|\), so the q-power condition is inherited. This proves the
strong group-share relation for every finite solvable admissible
group.

Apply it to the normalized \(G\)-valued table \(f(x,y)=g_{xy}\).
Independently choose one shared uniform label \(o\in D\). The
parties' final outputs are
\[
 A=A_G(o),\qquad B=B_G(o)=g_{xy}(A_G(o)).
\]
For every particular group-share transcript, the map \(o\mapsto
A_G(o)\) is a permutation of the whole \(D\), so \(A\) is uniformly
distributed. The support is exact, hence this is exactly the
uniform permutation box. No other shared random tape or group
uniformization is needed. Reverse the fixed local gauge
relabellings to recover the original table.

The finite program is implemented in the same literal prefix-history
model. Each local cursor stores only its own current data, consumes
one local digit per requested resource label, and ignores dummy
digits after its stable halt. A joint cursor used solely in the proof
projects to both local cursors under the actual modular pairing
recursion. After the fixed program length, the group relation holds
on every paired history. For each specified Alice label and each
resource history there is exactly one shared base label giving it;
this seed has mass 1/|D| and the Bob label is forced. The uniform
finite seed measure and true cumulative cylinder law therefore
prove exactness and a deterministic finite stopping bound in precisely
the arbitrary-stopping model. This construction uses no postselection
or communication.

## Consequences and relation to prior sources

For the two-input modular target the normalized monodromy is
a cyclic group of order \(d\). The theorem recovers common-order
exact conversion iff \(d\mid q^k\) for some \(k\). For general
permutation boxes denominator divisibility is not enough.

* With \(q=2\), take four target labels and normalized table
  \(\pi_{11}=(1234)\), \(\pi_{12}=(12)\) and the base row/column
  identities. The monodromy is \(S_4\), with order 24 containing
  prime 3. Although all cell probabilities are dyadic, exact
  common-order PR conversion is impossible.
* With \(q=30\), take five target labels and the corresponding
  5-cycle and adjacent transposition. The monodromy is \(S_5\),
  nonsolvable. Its order primes all divide 30 and the target
  alphabet divides 30, yet no common-order exact conversion
  is possible, even with unbounded a.s. stopping and arbitrary
  ordinary randomness.

These examples are supraquantum permutation resources; no quantum
realizability is asserted. They illustrate the full group condition,
not separate numerical claims.

The primary reference for the original modular order question is
Bodor, Kálmán and Koniorczyk, *Error-free interconversion of nonlocal
boxes*, Phys. Rev. A 106, 012223 (2022),
https://doi.org/10.1103/PhysRevA.106.012223, arXiv:2201.09554v2
§IV. Their prior crossed exact conversion is credited, as are the
standard radix constructions of Barrett et al. (2005). Forster
and Wolf, arXiv:0808.0651v4, *Bipartite units of nonlocality* (2011),
give the general rational NS permutation-box lift and approximate
simulation framework. The present result concerns **exact literal
uniform permutation-box targets under one common predetermined
order**. It neither contradicts their approximation universality
nor purports to classify every arbitrary NS coarse-graining.

Bounded primary literature searches for a permutation-box
solvable group / common-order / wreath product classification
found no matching result. This is not an exhaustive priority
claim. The grouped workspace retains the earlier exact
finite-vs-finite-expected universality and optimal modular
conversion proofs separately.

## Verification state

The exact mathematical proof and final literal source were independently
reviewed by APPT Max, including the triangular history group, finite
halting cylinder, conjugate kernel, every orbit, extension program,
local-only cursors, actual cumulative resource pairing, finite uniform
base-label measure and deterministic stopping bound.

All 22 exact Lean modules passed a fresh isolated source-only replay
with warnings as errors; exported main theorems depend only on
propext, Classical.choice, Quot.sound.

- TriangularGroup: actual finite triangular subgroup, abelian kernels,
  solvability and exact q-power cardinal.
- PermutationProtocol: arbitrary-input stable local protocol, gauge
  normalization and actual dense four-context history loops.
- MonodromyNecessity and MonodromyTape: arbitrary ordinary-tape
  stopping/support, quotient onto each faithful orbit action and
  every orbit witnessed by a positive target cell.
- WholeMonodromy: collective faithful embedding into the orbit
  action quotients.
- SyncProgram, SolvablePrograms: actual finite common-order recursive
  query syntax, sequential local composition, abelian cell and
  derived-series kernel extension construction.
- SyncProgramLaw and WholePrograms: exact physical recursive finite
  law, nonsignalling marginals, local output pushforward and uniform
  shared-label construction.
- ProgramCursor, ProgramTapeBridge: explicit implementation of the
  finite syntax in the same literal GProtocol prefix model; output
  stability, physical paired histories, exact cylinder law and the
  uniform ordinary finite seed.
- MonodromyExact: final full raw iff
  CommonMonodromy.raw_common_order_exact_iff, and the equivalent
  deterministic bound CommonMonodromy.raw_common_order_bounded_iff.

The final iff quantifies every finite pair of external input alphabets,
every finite nonempty output alphabet, every permutation table, every
q≥2, arbitrary normalized outer probability for ordinary tapes and
actual independent uniform resource digits. Its necessary condition
is the entire normalized monodromy group, not merely an orbit
parameter. Its sufficient implication uses the very same raw model
and a finite deterministic bound, not a different proxy.
