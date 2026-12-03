# Independent mathematical audit: infinite projected equality-facet family
3 December 2026, 10:50 UTC approximate checkpoint. Private audit; no external
posting, no new formal endpoint asserted.

Audited manuscript PROOF.md SHA256:
bc6fbdeab2a4d3adc33b932527095be89b59bbb00bfd51a83353e1f4aaead264

## Exact source and scope
I re-read the primary source R. Faleiro, F. Hirsch, E. Zambrini Cruzeiro,
N. Gisin, "Bell inequalities from outcome equalities",
https://arxiv.org/html/2603.17030v2 (5 Oct 2026 revision), in particular
the bipartite equality definition (line 44), scenario and classical
projection definitions (51--68), fixed-output saturation statement (85),
and conjecture paragraph after the NS observations (105). The audited
inequality uses precisely z_xy=sum_a p(a,a|x,y) in the fixed-k, m-input
smells local polytope. The relevant conjecture's strict Q<NS clause is
false for these facets; L<Q still holds. The extension is not a theorem
about ordinary full-probability facets, all Bell facets, or the remaining
Gill question. Its k+6 inputs imply k is below the saturated m+1 alphabet,
so there is no conflict with the separate saturated-output theorem.
Zero POVM effects for unused labels are legitimate possibilities in the
fixed finite common outcome alphabet; no nonzero-rank condition is needed.

## Base root and graph checks, independently reproduced
I transcribed the displayed 10x10 matrix, Alice/Bob ray lists, monitor sets,
G13 deletion rows and four-color row into an independent lightweight JS
check. The six positive cells (0-based) are (0,1), (1,2), (2,3), (5,5),
(8,7), (9,9): precisely the duplicated matching rays 1,2,3,7,11,13.
The 36 negative cells contract to 36 DISTINCT nonsingular edges.
Original apex 13 is adjacent to every ray 0..12; removing it yields
exactly the stated 23 edges of G13. All 13 deletion rows are valid
3-colorings off their deleted vertex, and the stated 4-coloring of G13
is valid. The already strict original finite bound L=5 precludes a
4-coloring of the apex graph, so G13 cannot be 3-colorable; hence chi=4.
All monitor indices are valid; their ray images are each integer 0..13,
exactly once. Each duplicated nonapex ray's monitor has no tested negative
edge to the original apex (the edge uses its other copy). Original apex
Alice monitor row 9 has W(9, Bob-ray-2 index 2)=0. These checks establish
all base-specific hypotheses without higher-dimensional facet enumeration.

## General t and exact local/physical values
For t=k-4, the added test graph is exactly G13 joined to a clique of
t+1 apexes, since each new apex has one negative to the monitored copy of
every old vertex, including each earlier apex once, and one own positive.
Thus 6+t positives, 36+14t+t(t-1)/2 negatives. A perfect classical word
in k colors would synchronize all copies and properly color this join,
which needs k+1 colors. So its integer score is <=6+t-1=k+1.
An old tight base word extended by one distinct reserved label per added
apex attains this. All negative edges to new apexes then pass. The existing
physical four-dimensional maximally-entangled quaternion PVM realizes all
base tests perfectly; pad its old measurements by zero effects and give
both new inputs of each apex its own distinct label deterministically.
The actual Born strategy passes every added test. Coordinate bounds
0<=z<=1 give S<=6+t, so Q=NS=S=6+t=k+2 attained.

Deleting any nonapex frees a 3-color root coloring, then t+1 singleton
apex colors; deleting an apex frees the four-color root plus t remaining
apex colors. Both require exactly k available colors. This is the
inductive witness resource.

## General normal elimination, independent proof checks
For induction t->t+1, lift every old tight word with both new inputs equal
to the fresh color. Its new row/column old crosses are all zero; new
diagonal equals one. Constancy of a candidate normal implies old-old
restriction proportional to the previously established W_t. Subtract
that multiple of W_{t+1}; all old-old coefficients then vanish, and the
normal's constant is its new diagonal coefficient. No equality of
old-old coordinate words is needed in subsequent witnesses.

Unmonitored witness:
For nonapex duplicated v, a k-coloring of G_t-v gives the original apex
its own color. Assign that color to v's monitor (which has no tested
negative edge to the original apex), and the fresh color to v's
unmonitored copy. For the original apex v=13, use the deletion coloring
root G13-2 with ray2 alone in its fourth color, and all other apexes
distinct: old Alice9 has no negative comparison with Bob ray2, so the
unique ray2 color is legal there. For an added old apex v, use the
original apex singleton color on monitored Alice v: its edge to the
original apex is from old Alice9 to Bob v by the explicit triangular
monitor rule, and there is no negative edge from Alice v to old Bob9.
Assign both new apex inputs the fresh color. Every old negative and
every added test passes; precisely the old positive consistency test
fails. Relative to the reserved reference words the only distinct
cross row/column outside old-old is equality with that unmonitored
copy; new diagonal stays 1. Thus its coefficient vanishes individually.

Monitored witness:
Properly color G_t-v in k old colors and give v (every copy) the fresh
color. Put the same fresh color on both new inputs. This is a proper
old graph coloring in k+1 colors; exactly one new negative test fails
because each vertex has exactly one monitored copy. Any unmonitored
copy of v changes only the already zero coefficient. The monitored
coefficient must vanish.

Diagonal witness:
Properly color old graph using the three-color deletion row G13-0,
give ray0 unique fourth color, original apex unique fifth color, other
old apexes distinct additional colors. Assign new Alice original
apex color (absent among old Bob monitors: original apex monitored
Alice), new Bob ray0 color (absent among old Alice monitors: ray0
Bob-only). These colors differ, so only new positive diagonal fails,
all tested negatives pass. Thus new diagonal must vanish as well.

This proves the linear annihilator of all tight-word differences is
exactly span(W_{t+1}). With >=3 outcomes, the projected local set
contains the zero matrix and every single-cell unit matrix, so its
affine dimension is (10+t+1)^2. The nonempty exposed tight face is
codimension one; positive and negative multiple entries show it is not
a coordinate positivity facet. Base t=0 is the already strict finite
result. Hence the symbolic induction gives every k>=4, without
enumerating larger polytopes.

As an independent transcription sanity check (not the proof), I also
constructed every unmonitored, monitored and diagonal single-failed-test
witness directly from the displayed rows for t=0,...,5. All 156 words
had exactly the intended single failed test; no errors.

## Abstract Lean witness induction
The manuscript's proposed abstraction retains exactly the required
properties. DropVertex for an old vertex and DropUnmonitored for an old
setting extend by the fresh color on both new inputs. DropVertex of the
new apex uses previous ExtendedPerfect in k+1 old colors. To drop new
Bob (the unmonitored new copy), use previous ExtendedPerfect and assign
new Alice the color missing from all old Bob monitors; every new
non-ignored negative passes, positive to dropped Bob ignored.
ExtendedPerfect of the extended system uses previous perfect word
with its two different exclusive colors, and a distinct fresh color
for both new apex inputs, preserving the opposite-monitor absences.
This abstraction genuinely justifies the normal witnesses. I did not
fresh-compile the in-progress Lean sources.

## Decision
No mathematical gap found in the exact audited manuscript. The claimed
infinite family is a genuine strengthening of one previously checked
counterexample, not a separate independent problem solve, and should not
be described as a new general quantum coloring separation. Existing
G14 coloring and quaternion construction attribution is preserved.
Formal status and public status remain separate; no priority or
human-review claim, no ordinary-polytope facetness beyond base, and no
assertion of the full Gill conjecture.
