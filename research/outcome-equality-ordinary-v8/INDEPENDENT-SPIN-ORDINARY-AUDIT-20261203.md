# Independent audit: ordinary sharp excess-three Bell facets

3 December 2026. Mathematical audit PASS of the following exact files:
- ORDINARY-EXCESS-PROOF.md: d0075a01a42fdea3ba68f715a2d13c866b3286e8afd4adbca2f74a266d34dba8
- canonical-3.json: 027c7a4bbe51076cb2360a22ff3805a0a050b3decb29fe924eda30d2aed217bd
- verify_canonical.py: e8ce805199b8b6e2998b1870f9ec252466ccf1a2a00e0633f0445c518152ba32
- independent-canonical-replay.log: 901233d32b4f01eff44dee2e6261dd7126b04957a1844c378ed766c8f26ee1cb

No mathematical gap found. This extends the already audited projected
sharp setting theorem to ordinary facets, same physical 4-dimensional
perfect quantum strategy, rectangular settings (k+3,k+64) for every
k>=12. No claim of ordinary ternary facetness, the lower Gill conjecture,
historical priority for ordinary tight pseudo-telepathy, or completed
Lean verification of this new extension.

## Score and certificate

I independently reconstructed the 12 positive and 858 negative active
comparisons at k=12 from the mathematical description, including the
reversed 0--2 anchor orientation, 64 product-palette blockers and the
extra--anchor palette exclusions. I checked every encoded base word
and every selected one-setting modification has score exactly 11.
The source verifier uses ordinary modular row-swapping Gaussian
elimination; my independent replay used packed ternary bit masks
for +1 and -1, independent explicit four-label contrast tables, and
incremental lowest-pivot elimination over F3. All 3511 selected rows
gave full rank, 64 blocker matrices each of sizes 15/15/16 for the
antisymmetric/symmetric/diagonal-label tests and final anchor matrices
of sizes 180/180/207. All are square integer matrices, so invertibility
over F3 implies nonzero integer determinant and invertibility over R.
No numerical-rank inference.

## Normal elimination

The ordinary score F includes constant, marginals and full joint
tables. Global label permutations preserve every tight word. For
disjoint pairs (i,j),(l,m), (1-sigma)(1-tau) kills all marginals and
joint terms not across the two disjoint supports. On the two supports
the surviving signed tables are exactly r(u)s(v)D and s(u)r(v)D',
with D,D' the two four-distinct mixed contrasts. Pair interchange
and addition/subtraction isolate the symmetric D+D' and antisymmetric
D-D' systems. Relabeling makes their four letters canonical; the
rank certificates eliminate both, hence D=D'=0 for every cell.

For each real joint table, fixing reference row r and q outside {r,u}
defines R(u)=M(u,q)-M(r,q). The four-distinct mixed contrast implies
M(u,v)=R(u)+M(r,v) for every v outside {u,r}; v=q is the defining case.
Define S(v)=M(r,v) off r. To show S(r) independent of u, choose a spare
q outside {u,u0,r}; the mixed contrast on rows u,u0 and columns r,q
does exactly that. Thus offdiagonal entries are additive R+S and
can be absorbed into local margins. Remaining joint entries are
label-dependent multiples of equality. A single global swap yields
the canonical diagonal-label features and both types of margins.
The third integer rank system eliminates every respective coefficient
difference. F is globally a constant plus an equality score, which
the strict projected normal theorem makes proportional to W on all
deterministic words. The score is not globally constant. This handles
all affine/no-signalling gauge relations, not merely a redundant ambient
matrix rank.

The ordinary dimension is exactly (1+m(k-1))(1+n(k-1))-1: retained
marginals plus retained joint events reconstruct all omitted probabilities,
and omitted-letter background + one-setting replacements + two-setting
interaction differences generate each nonconstant coordinate. At the
base this is 166*837-1=138941; the normal-space conclusion gives face
dimension 138940.

## General lift and seed fidelity

Every underlying vertex has exactly one monitored copy (all Alice
anchors/extras and all Bob blockers). Only Bob anchor copies are
unmonitored. Delete an anchor's two copies: put every extra on its
now-unused label, each blocker on a distinct-from-it own tag. Delete an
extra p: every blocker uses its p-tag; all other extras choose own
palettes. Delete blocker t: choose its tuple at extras; every remaining
blocker uses some differing tag. All old constraints away from the
deleted vertex pass, including oriented anchor negatives. Delete
only B_i: old A_i stays i, extras all use i, each blocker avoids i;
all remaining comparisons pass. ExtendedPerfect with one extra output:
old anchors own labels, extras own palettes, blockers exclusively
fresh output. Monitored Alice omits fresh label and monitored Bob
omits every old label, so two distinct omitted labels exist.

The earlier independently audited analytic ordinary apex lift uses
exactly these seed conditions; it is valid for rectangular settings
since mixed old contrasts and gauge absorption only require one old
setting on each side. Reserved new label in a perfect word is excluded
among all old monitors, hence all old inputs by positive consistency;
old perfect word impossible. Tight old words extend on reserved label.
All three seed conditions propagate as in the existing formal abstract
lift (new Alice copy monitored, new Bob copy unmonitored). The ordinary
normal argument remains unchanged: old facet restriction with each
excluded color and at least five total colors makes the proportionality
constant agree and eliminates all old-old mixed contrasts. Tight
delete-unmonitored and delete-vertex words isolate new-cross terms;
ExtendedPerfect with distinct omitted labels isolates new diagonal
and offdiagonal values. Real ordinary facetness follows at every k>=12.
Quantum/nonsignalling saturation persists by deterministic fresh outcome
for both new settings. The companion two-excess result therefore supplies
the sharp setting excess three for these ordinary examples as well.

This is a complete mathematical audit and independent exact finite rank
replay, not an independent Lean replay of the yet-in-progress extension.
