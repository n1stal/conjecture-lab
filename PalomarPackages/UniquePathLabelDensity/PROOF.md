# The exact maximum-density proposal for unique-path-labelled graphs is false

## Source and result

Mehrabian, Mitsche and Prałat, *On the Maximum Density of Graphs with Unique-Path Labelings*, SIAM J. Discrete Math. **27** (2013), 1228–1233, [DOI 10.1137/120898528](https://doi.org/10.1137/120898528), [preprint arXiv:1211.2641v1](https://arxiv.org/abs/1211.2641v1), define a good edge-labelling to be one with at most one nondecreasing path between any ordered pair of vertices. Let \(f(n)\) denote the maximum number of edges of such a graph on \(n\) vertices. Let

\[
b(n)=\sum_{j=0}^{n-1}\operatorname{popcount}(j).
\]

Their construction establishes \(b(n)\le f(n)\). In Section 3 they ask whether it is optimal, i.e. whether \(f(n)=b(n)\) for all \(n\). We refute this proposed identity. In particular,

\[
\boxed{f(18)\ge36>35=b(18).}
\]

The result does not contradict the established upper bound \(f(n)\le\tfrac12 n\log_2 n\). In fact, the following construction produces an unbounded additive gap above \(b(n)\).

## A family of cyclic bipartite graphs

Fix positive integers \(d,m\) with \(m\ge2^{d-1}\). Let the vertex set be

\[
V=(\mathbb Z/m\mathbb Z)\times\{0,1\}.
\]

For every \(r=0,\ldots,d-1\), include the perfect matching of edges

\[
(x,0)\;--\;(x+2^r-1,1),\qquad x\in\mathbb Z/m\mathbb Z,
\]

and label those edges \(r\). All additions in the first coordinate are modulo \(m\). The shifts \(2^r-1\) are distinct modulo \(m\), since they lie in \([0,m-1]\). Hence this is a simple bipartite graph, and its \(d\) matchings are pairwise disjoint. It is \(d\)-regular and has precisely \(dm\) edges.

Any nondecreasing path in this graph uses strictly increasing labels: two consecutive edges of the same label would coincide, and the path would return immediately to the preceding vertex. Given its starting vertex, a strictly increasing list of labels determines at most one walk, since each label is a matching. We show that distinct such lists always give distinct endpoints.

Start at \((x,0)\). For \(j\ge1\), consider all increasing lists using labels from \(\{0,\ldots,j-1\}\), including the empty list. We claim that their endpoints are in bijection with the following two sets, with each endpoint achieved exactly once:

\[
\begin{aligned}
A_j&=\{(x-t,0):0\le t<2^{j-1}\},\\
B_j&=\{(x+t,1):0\le t<2^{j-1}\}.
\end{aligned}
\]

The case \(j=1\) follows from the zero-shift matching: the two lists are empty and \([0]\), with endpoints \((x,0)\) and \((x,1)\).

Suppose the claim holds for \(j<d\). Lists not using label \(j\) retain their previous endpoints. Lists using label \(j\) append it at the end. The new endpoints in side 0 arise from the old side-1 endpoints, with offsets

\[
t-(2^j-1), \qquad 0\le t<2^{j-1},
\]

so they are exactly \(-t'\) for \(2^{j-1}\le t'<2^j\). Similarly the new endpoints in side 1 arise from the old side-0 endpoints, with offsets

\[
(2^j-1)-t, \qquad 0\le t<2^{j-1},
\]

so they are exactly \(+t'\) for \(2^{j-1}\le t'<2^j\). In each side, the two intervals are disjoint modulo \(m\), because their union has length \(2^j\le m\). Every endpoint thus occurs exactly once among all the lists, proving the induction.

Starting on side 1 follows from the graph automorphism \((x,b)\mapsto(-x,1-b)\), which preserves every matching and label. Consequently from every starting vertex there is at most one strictly increasing walk to each endpoint. In particular the same holds for nondecreasing simple paths, so this is a good edge-labelling.

The distinctness argument applies to ordered pairs: it does not assume that reversal of a path is increasing. The construction also works if one insists on pairwise distinct real edge labels. Refine the integer label of each matching to distinct values in its own disjoint short real interval, maintaining the order of the matchings; a simple path with increasing refined labels must have increasing matching labels.

## Explicit 18-vertex counterexample

Take \(m=9,d=4\). The four shifts are \(0,1,3,7\) modulo 9. Each of the four matchings has nine edges. Thus \(|V|=18\), \(|E|=36\), and the label argument above gives a good edge-labelling.

The integers from 0 through 15 have 32 binary ones altogether, since each of the four binary positions is set in exactly eight of them. The integers 16 and 17 contribute one and two more ones, respectively. Thus \(b(18)=32+1+2=35\).

## Stronger consequence: the gap is unbounded

For every \(d\ge4\), take \(m=2^{d-1}+1\). Our graph has \(n=2^d+2\) vertices and \(d2^{d-1}+d\) edges. Moreover

\[
b(2^d+2)=d2^{d-1}+3,
\]

because among the \(2^d\) binary strings of length \(d\) there are \(2^{d-1}\) ones at every position, and the next two integers contribute \(1+2\). Hence

\[
\boxed{f(2^d+2)-b(2^d+2)\ge d-3.}
\]

This closes the universal equality question, and gives an unbounded additive separation. It does not determine the true function \(f\).

## Stronger consequence: linear separation

Take instead m=9·2ᵗ and d=t+4. The same construction has 18·2ᵗ vertices and (9·2ᵗ)(t+4) edges. The binary-weight identity b(2n)=2b(n)+n follows by pairing 2k with 2k+1: their popcounts are respectively the popcount of k and one more.

Since b(18)=35, induction on t gives

\[
b(18\cdot 2^t)+2^t=(9\cdot 2^t)(t+4).
\]

Thus our gap is linear along this subsequence:

\[
\boxed{f(18\cdot2^t)-b(18\cdot2^t)\ge 2^t=(18\cdot2^t)/18.}
\]

This stronger consequence is also certified in Lean by `UniquePathLabel.cyclic_linear_gap`.

## Formal verification

`Solution.lean` proves `UniquePathLabel.not_popcount_upper : ¬PopcountUpper` for the actual source model, using Mathlib's finite simple graph and vertex-simple path predicate. The explicit 18-vertex instance, unbounded additive gap and linear separation are all formalized. The latter is `UniquePathLabel.cyclic_unbounded_gap` for every j ≥ 3 (d=j+1).

The proof defines the four matching involutions, verifies edge symmetry and absence of loops, derives that nondecreasing simple paths have strictly increasing matching labels, and proves that the increasing list is determined by its start and endpoint. A finite kernel-checked endpoint test covers all 18 starts and all 16 increasing lists; the lemma translating arbitrary increasing paths to these lists is proved generically. The 36 labeled edges inject into the actual graph edge set. The popcount sum for 18 is exactly 35. The final contradiction needs only the edge lower bound, although the construction's exact number of edges is 36.

The general proof encodes each sorted list into a natural offset and side, starting at (0,false); adding round r maps (t,b) to (2^r−1−t,!b). Induction on the largest permitted round proves the offset bound and injectivity of this encoding. The actual modular matching walks are then identified with these signed offsets, and distinct bounded offsets have distinct residues. Finally the binary weight is computed using the exact Mathlib sum-of-digits formula and the contributions of the next two integers.

All finite checks use `decide +kernel`; no native-decision oracle is used. The selected theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.
