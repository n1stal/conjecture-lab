# An infinite family of tight outcome-equality Bell games with perfect quantum value
**Internal research proof, 3 December 2026 10:40 UTC.** This strengthens the separately pinned finite counterexample to Faleiro–Hirsch–Zambrini Cruzeiro–Gisin; it is not an additional independent problem solve, and is not yet a Lean endpoint. No new ordinary-polytope facet assertion. No modification of the pinned publication.

## Theorem
For every integer k≥4 there is a genuine proper facet of the bipartite outcome-equality local polytope with k+6 inputs per party and k common outcomes, whose optimal values are
[
L=k+1,qquad Q=\mathrm{NS}=S=k+2.
]
The perfect quantum value is realized in local Hilbert dimension four for every k, with legal zero effects for unused outcomes. This disproves the proposed strict quantum-to-NS gap for arbitrarily large fixed output alphabets. It remains entirely consistent with their separate lower clause (L<Q) and with our distinct saturated-output theorem, since k<k+7=min(inputs)+1. We do not claim minimal input size, historical priority beyond the specific equality-facet construction, ordinary-polytope facetness for k>4, or a solution to Gill's full question.

## Explicit weights
Set t=k−4, with indices 0,...,9+t for each party. The original ten input rows/columns use the exact matrix below, copied from the strict finite counterexample. Its underlying ray maps are
[
\nu_A=(1,2,3,5,6,7,8,9,11,13),quad
\nu_B=(0,1,2,3,4,7,10,11,12,13).
]
[
W_0=\begin{pmatrix}
0&1&0&-1&-1&0&0&0&-1&0\\
-1&0&1&0&0&0&0&0&0&-1\\
0&0&0&1&0&0&-1&0&0&-1\\
-1&0&0&0&0&0&-1&-1&-1&-1\\
0&0&0&-1&0&-1&0&-1&0&-1\\
0&0&-1&0&0&1&0&0&-1&-1\\
-1&-1&-1&-1&0&0&0&0&0&-1\\
0&0&-1&0&-1&0&-1&0&0&-1\\
-1&0&0&0&-1&0&0&1&0&-1\\
-1&-1&0&0&-1&0&-1&0&-1&1
\end{pmatrix}.
]
Let A-monitor indices be (M_A=\{0,3,4,6,7,9\}), and B-monitor indices (M_B=\{0,2,3,4,5,6,7,8\}). Exactly one copy of each of the 14 old rays is marked by these sets. Add t new apex vertices, each with one input on each side at index 10,...,9+t. Their monitor is the Alice copy. For each added index j:
- its diagonal entry is +1;
- for each base Alice index i<10, W(i,j)=−1 iff i∈M_A, else 0;
- for each base Bob index i<10, W(j,i)=−1 iff i∈M_B, else 0;
- among added off-diagonal pairs W(i,j)=−1 when i<j, and 0 when i>j.
All old coefficients are unchanged. This is an explicit signed matrix for every k. There are 6+t=k+2 positive tests, and (36+14t+t(t−1)/2) negative tests.

Equivalently a positive cell requests equality of outcomes, a negative cell requests inequality. Let z be the cross-party equality probability table, and F_t(z)=sum of weighted cells. The score is the number of positive tests minus the number of failed tests for deterministic strategies. See the pinned finite paper for the precise original equality projection, full physical Born model, and attribution to the G14 quantum coloring literature.

## Classical facts about the base graph
Contract the six duplicated vertices by their positive tests. The 36 negative tests are exactly 36 distinct simple edges, as checked directly in the displayed matrix; vertex 13 is adjacent to all other 13. Let G13 be the restriction to vertices 0,...,12. Its 23 edges are
`(1,3) (1,4) (1,12) (2,0) (3,10) (5,0) (5,10) (5,11) (5,12) (6,3) (6,7) (6,11) (7,2) (7,12) (8,0) (8,1) (8,2) (8,3) (9,2) (9,4) (9,10) (11,0) (11,4)`.
The already-checked original base inequality has classical value 5, algebraic value 6, and all active coordinate values vary along its exposed facet. In particular no classical four-coloring of the whole contracted graph exists. The graph G13 therefore has chromatic number at least four (a three-coloring plus new color for the apex would give four). The following explicit colorings supply the criticality and four-coloring facts, independently of invoking the facet variability argument.

The four-coloring of G13 is
`0 0 1 1 1 1 0 2 2 0 2 2 3`.
For each v=0,...,12 the row v below assigns three colors to all vertices other than v (the listed entry for v is ignored):
[
\begin{array}{c|rrrrrrrrrrrrr}
v&0&1&2&3&4&5&6&7&8&9&10&11&12\\\hline
0&0&0&0&1&2&0&0&1&2&1&2&1&2\\
1&0&0&1&0&1&1&1&0&2&0&2&2&2\\
2&0&0&0&1&1&1&0&1&2&0&2&2&2\\
3&0&0&1&0&1&1&1&0&2&0&2&2&2\\
4&0&0&1&1&0&2&0&2&2&2&0&1&1\\
5&0&0&1&1&2&0&0&2&2&0&2&1&1\\
6&0&0&1&1&1&1&0&0&2&0&2&2&2\\
7&0&0&1&1&1&1&0&0&2&0&2&2&2\\
8&0&0&1&2&1&1&1&0&0&2&0&2&2\\
9&0&0&1&1&2&2&0&2&2&0&0&1&1\\
10&0&0&1&1&2&2&0&2&2&0&0&1&1\\
11&0&0&1&1&1&1&2&0&2&0&2&0&2\\
12&0&0&1&1&1&1&0&2&2&0&2&2&0
\end{array}.
]
Check each listed edge not incident to v: its two entries differ. Thus G13 is vertex-critical with χ=4.

For t≥0, the graph on underlying vertices imposed by the nonzero comparisons is G13 joined with a clique of t+1 apexes (one original, t added). Its chromatic number is 4+(t+1)=k+1, whereas deleting any one vertex leaves a k-colorable graph. These statements follow by giving disjoint palettes to each join part and using the displayed deletion rows.

## Optimal values
A perfect classical word would synchronize every duplicated vertex (all positive comparisons hold) and properly color the graph G13 joined with the (t+1)-apex clique using only k colors. This is impossible. Deterministic scores are integers at most S−1=k+1; by convexity this is also the local bound. Conversely take any old tight word of W_0 in its four colors and give each added apex its own distinct unused color. Every added test holds, so the local value is exactly 5+t=k+1.

Use the original quaternion rank-one PVM strategy on the normalized maximally entangled state of local dimension four for the original inputs. Append zero projectors for the t extra answer labels. For each added apex, both parties give its own reserved distinct label deterministically (identity effect for that label and zero for all others). All positive comparisons hold with probability one; every negative comparison, original or added, holds (disequality) with probability one. Hence F_t=k+2. Since every normalized probability behavior has each z coordinate in [0,1], the algebraic upper bound is precisely the number of positive coefficients, k+2, and all three maxima Q,NS,S are attained.

## Facet lifting argument
Assume W_t is a proper projected facet for its original k-color scenario (verified base t=0). Extend by one index for each party and one fresh color, with the monitor rule above. Write A*,B* for these new inputs. It suffices to show that any real coefficient table U with constant linear score on all tight deterministic words of W_{t+1} is proportional to W_{t+1}. Indeed the projected local polytope has full affine dimension (contains 0 and every single-cell unit matrix, since k+1≥3); the annihilator of the exposed face's direction space must then be exactly one-dimensional.

1. Reserve the new color for the new apex A*,B*, and lift every old tight word unchanged. This is tight for W_{t+1}; both new cross row/column entries are zero and new diagonal equals one. Therefore the old-old restriction of U has constant score on all old tight words, hence is a scalar multiple of W_t. Subtract that same multiple of W_{t+1} from U. We may now assume U is zero at every old-old coordinate. Its constant on the new tight face, by the reserved-color base words, is its new diagonal coefficient.

2. **Eliminate unmonitored anchor-comparison coefficients individually.** Every unmonitored old input is the nonmonitor copy of a duplicated underlying vertex v; the other copy is its monitor. There is a k-coloring of the remaining old graph G_t−v such that the monitored copy of v can receive a color absent from all its tested negative neighbors. Specifically:
   - A duplicated nonapex ray v has a monitor chosen on the opposite copy from the unique edge to the original apex (direct check from W_0 and monitor sets). The original apex's singleton color is available at the monitor of v in the displayed k-coloring of G_t−v.
   - The original apex v=13 is monitored on Alice. That old Alice row 9 has no negative comparison with ray 2 on Bob. Use the displayed 3-coloring of G13−2, give ray 2 a unique fourth color, and use distinct additional colors for all remaining apexes. The monitored original apex copy may take the color of ray 2.
   - Any added old apex v has monitor on Alice; by the triangular rule its edge to the original apex uses its Bob copy (old Alice 9 to Bob v). The original apex's singleton color in G_t−v is therefore available at its monitor.

   Color every other old vertex accordingly, put the available old color on the monitor of v, and the *new* reserved color on its unmonitored copy. Both new apex inputs receive the new color. This word passes all old negative comparisons, all old positive comparisons except the consistency edge for v, and every new comparison, because the old copy using the new color is unmonitored. It has exactly one failed test, hence is tight. Relative to the reserved base words of step1, the only changed coordinate outside the old-old block is the single new cross comparison with that unmonitored copy, from 0 to 1; the new diagonal stays one. Constant score forces its U coefficient zero. Do this for each unmonitored input.

3. **Eliminate monitored anchor-comparison coefficients individually.** For any old underlying vertex v, color G_t−v with k old colors and give v (both copies, when present) the new reserved color. Both new apex inputs also give the new color. All old comparisons hold. Exactly the one monitored neg comparison between v and the new apex fails, so the word is tight. New diagonal remains one. Among monitored old-to-new comparisons only the coefficient for v changes. The possible other copy of v is unmonitored and already has coefficient zero from step2. Thus constancy forces the monitored coefficient zero.

4. **Eliminate new diagonal.** Properly color the entire old graph with k+1 colors as follows: use the displayed 3-coloring of G13−0; give ray 0 a unique fourth color, the original apex a unique fifth color, and the other old apexes their own distinct colors. Ray 0 is Bob-only and monitored; the original apex is monitored on Alice. Give A* the original apex's color and B* the ray-0 color. These are distinct, so the new positive consistency test fails. Every old test holds. The new Alice label occurs only at an old vertex monitored on Alice (not among Bob monitors), and vice versa for the new Bob label. Hence every new monitored negative comparison holds. The word is tight with new diagonal zero. Since all other U coefficients are zero, its constant value is now zero; comparison with step1 gives zero for the last U coefficient.

Therefore the only normals are multiples of W_{t+1}, and its face is a genuine facet in the full projected space. The induction covers all k≥4 without numerical enumeration of higher-dimensional polytopes.

## Formalization strategy
A direct abstract lift uses Option to add one setting each side and one output. Maintain maps from settings to underlying vertices, bijective monitored representatives, positive tests exactly matching duplicated copies, signed unit weights, and three witness properties:
- DropVertex(v): all tests away from v can be passed in old colors.
- DropUnmonitored(Alice x or Bob y): all tests away from that single unmonitored setting can be passed in old colors.
- ExtendedPerfect: in one extra output, all current tests pass with two distinct colors unavailable on the opposite-party monitored settings.

These properties lift uniformly. Dropping an old vertex or setting, extend its old witness with both new apex inputs equal to the fresh color. Dropping the new vertex uses the previous ExtendedPerfect. The new Bob input is unmonitored; drop it by using previous ExtendedPerfect and the color unused among Bob monitors on new Alice. Finally lift ExtendedPerfect into two extra outputs using a fresh deterministic color for both new apex inputs, preserving the two earlier exclusive colors. This removes the need to formalize graph chromatic join induction; only the small explicit base witnesses need verification. The generic normal-elimination proof is exactly steps1–4.

**Status:** mathematical proof complete; base original finite theorem is strict Lean verified. Infinite-family general endpoint not yet compiled. No submission or publication until independent verification. Prior G14 graph-coloring gap and quaternion basis are credited as in the original finite paper; the extension does not assert a new graph-coloring separation.

