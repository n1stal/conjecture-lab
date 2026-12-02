# The sharp general ladder-avoidance bound for two-connected inversion graphs

## Main theorem

For every integer $r\geq3$, let $L_r=P_r\square K_2$ be the ordinary ladder graph with $r$ rungs. If a permutation $\pi\in S_n$ has a vertex-2-connected inversion graph which has no induced copy of $L_r$, then
$$
  \operatorname{inv}(\pi)\geq \frac{3r-2}{2r-2}n-3.
$$
Equivalently, for $k=r-2\geq1$,
$$
 (3k+4)n\leq(2k+2)\operatorname{inv}(\pi)+6k+6.
$$
The theorem is unconditional and holds for every $n\geq3$. Moreover, for every $r\geq3$ and positive integer $t$, equality is attained at $n=2(r-1)t$ with $\operatorname{inv}=(3r-2)t-3$. Both the coefficient and additive constant are therefore sharp.

This extends the three-rung bound of Emil Verkama, [Permutation patterns and higher connectivity in inversion graphs](https://arxiv.org/abs/2611.17237), §6, Conjecture 6.2. Verkama explicitly suggests extending the result to longer ladders. The $r=3$ case was already proved by the [trureturing project](https://www.trureturing.org/research/verkama-2026-conjecture-62/); we do not claim that earlier case as a new resolution. The arbitrary-rung extension below is the new result. The prior Apache-2.0 geometry code is retained with attribution in `VerkamaGeometry.lean`.

## Proof

We use the northeast ear geometry established in Verkama's §2–3 and the existing trureturing Lean development. Identify each vertex with its position in the permutation diagram; an inversion is an edge between a point above-and-left of another point and that point.

An anchored induced ear run starts with a triangle or an induced square $3412$. Every subsequent step is either a singleton with $d\ge2$ neighbors already present, or a northeast double ear. Such a double ear inserts a new topmost point $u$ and a new rightmost point $v$. The old rightmost point $x$ is the only old neighbor of $u$; the old topmost point $y$ is the only old neighbor of $v$. The new edge $uv$ joins them. In position order,
$u<x<v$, every old point other than $x$ lies left of $u$, and in value order $\pi(v)<\pi(y)<\pi(u)$, every old point other than $y$ lies below $v$. Hence a double ear adds two vertices and exactly three inversions.

The existence of a complete run is established without the avoidance hypothesis. It follows from ordinary vertex-2-connectivity: start with an anchored triangle or square containing the original first and smallest points; at any proper stage first try a singleton with at least two old neighbors. If no such point exists, the deletion-connectivity assumption and boundary-path argument give distinct old attachments and two outside points joined into a northeast double ear. Each permitted extension preserves deletion-connectivity in the stage, and the number of missing points strictly decreases. This is the previously formalized geometry imported with full attribution.

### Terminal ladders persist through one cheap singleton

A terminal $t$-rung ladder is an induced ladder on selected points in the current diagram, whose last rung consists of the current topmost and rightmost points. A northeast double ear immediately extends such a ladder to $t+1$ rungs: on its selected points the new double ear has only the two stated attachment edges plus the new rung edge. Thus all the necessary nonedges are preserved.

Any double ear by itself creates a terminal 2-rung ladder, from its two old attachment points and the two new points. Moreover, that ladder is fresh: $u$ is third from the right, $v$ is third from the top, and the old attachment points $x,y$ lie second from the right and second from the top, respectively. The complete initial square has the analogous fresh property.

**Persistence lemma.** Suppose a terminal ladder was just made fresh by its last double ear. Inserting one new point $z$ with exactly two old inversion neighbors leaves a terminal ladder of the same number of rungs.

If $z$ is neither the new topmost nor the new rightmost point, retain the old selected points. If $z$ is the new topmost, its old neighbors are exactly the old points to its right. There are exactly two such points, so freshness forces $u<z<x$. Replace $u$ by $z$ in the last double-ear step on the selected ladder points; all earlier selected points and their order relations are unchanged. The defining inequalities for this double ear still hold: its top point has moved right but remains left of $x$, its value has increased, and every old point other than $x$ still lies left of it. This produces the same ladder with last rung $zv$, now globally topmost and rightmost. If $z$ is the new rightmost point, its old neighbors are exactly the old points above it, and the analogous argument places its value strictly between the old values of $v$ and $y$. Replace $v$ by $z$ in the final double ear. A point cannot be both new extrema and have two old inversion neighbors. This proves persistence.

All of these statements involve only the selected diagram points and maintain an actual induced ladder, rather than merely a count, a minor, or a non-induced subgraph. The Lean graph bridge explicitly embeds the recursively tracked ladder as an induced graph on `Fin r × Bool`, and its alternating rail names are turned into the conventional Cartesian-product ladder by exchanging rail names at odd rungs.

### The integer potential

Write $k=r-2\ge1$. On a current stage with $N$ vertices and $E$ inversion edges, put
$$
 D=(3k+4)N-(2k+2)E.
$$
A double ear increases $D$ by 2. A degree-two singleton decreases $D$ by $k$, and a singleton of degree at least three decreases it by at least $3k+2$.

We maintain the following disjunction as an invariant of every stage:

* **Unrestricted:** $D\le4k+6$.
* **Terminal:** for some $1\le t\le k$, there is a terminal ladder of $t+1$ rungs, and $D\le3k+6+2t$.
* **Fresh:** for some $1\le t\le k$, there is a fresh terminal ladder of $t+1$ rungs, and $D\le4k+6+2t$.

Initially a triangle has $D=3k+6$, so is unrestricted. An initial square has $D=4k+8$, and is fresh with $t=1$.

After a singleton from an unrestricted stage the potential stays below the unrestricted bound. A singleton from a terminal stage reduces the potential by at least $k$, so
$D\le3k+6+2t-k\le4k+6$, again unrestricted.

From a fresh stage, a degree-two singleton reduces the potential by $k$, and the persistence lemma gives the terminal alternative. A higher-degree singleton instead reduces $D$ by at least $3k+2$, so
$D\le4k+6+2t-(3k+2)\le4k+6$.

A double ear from an unrestricted stage gives a fresh ladder with two rungs and raises $D$ by 2, so the fresh bound holds at $t=1$. A double ear from a terminal or fresh stage extends the existing ladder by one rung and makes it fresh. It raises $D$ by 2, which is exactly covered by increasing $t$ to $t+1$. If the former $t=k$, the new ladder would have $k+2=r$ rungs, contradicting avoidance. Thus the new $t+1\le k$. The invariant is preserved in every possible case.

All alternatives imply $D\le6k+6$. At the final stage $N=n$ and $E=\operatorname{inv}(\pi)$, so
$$
(3k+4)n\le(2k+2)\operatorname{inv}(\pi)+6k+6.
$$
Dividing by the positive integer $2k+2$ and substituting $k=r-2$ proves the theorem. □

## Sharpness for every rung length

Write $s=k+1=r-1$, choose any integer $t\ge1$, and set $N=st$. There are $N$ pairs of positions $A_i,B_i$ for $0\le i<N$. The position number of $A_i$ is 0 for $i=0$ and $2i-1$ otherwise; the position number of $B_i$ is $2N-1$ for $i=N-1$ and $2i+2$ otherwise. These numbers are precisely $0,\dots,2N-1$, each once.

Send each $B_i$ to the position number of $A_i$ and each $A_i$ to the position number of $B_{\sigma(i)}$, where $\sigma$ swaps the adjacent indices $sj-1,sj$ for every $1\le j<t$ and fixes all others. This is a permutation.

Let $i,j$ index the pairs. Direct comparison of positions and values shows:
* there are no $B$–$B$ edges;
* $A_i B_j$ is an edge exactly if $i\le j+1$ and $j\le\sigma(i)+1$;
* the only $A$–$A$ edges are $A_{sj-1}A_{sj}$ at the swap boundaries.

The first two rungs form a square. At a non-boundary index $i\ge2$, inserting $A_i,B_i$ into the prefix is a northeast double ear, adding precisely three inversions and preserving vertex-2-connectivity. Its old attachments are $B_{i-1}$ and $A_{\sigma(i-1)}$. At a boundary $i=sj$ with $1\le j<t$, insert $A_i$ as a singleton with old neighbors $A_{i-1},B_{i-1}$, then insert $B_i$ as a singleton with neighbors $A_{i-1},A_i$. This adds four inversions and both insertions preserve vertex-2-connectivity. Thus
$$
E=4+3(N-2)+(t-1)=3N+t-3=(3k+4)t-3.
$$

It remains to exclude the longer induced ladder, rather than just exhibit an edge count. At a boundary $h=sj-1$, let the left side consist of indices at most $h$, and the right of indices above $h$. The edge rules imply that every crossing edge either has $A_h$ as its left endpoint or is the single edge $B_hA_{h+1}$. Further, $A_h,B_h,A_{h+1}$ form a triangle.

Any induced ladder intersecting the right side can use no left vertex except possibly $A_h$. Indeed, suppose it uses a left vertex other than $A_h$. If $A_h$ were absent, the one possible crossing edge $B_hA_{h+1}$ would contradict deletion-connectivity unless $B_h$ were the sole left vertex; in that special case its degree within the ladder would be at most one, again impossible. Hence $A_h$ belongs to the ladder. Delete it. There are still surviving ladder vertices on both sides, so the ladder's deletion-connectivity forces the remaining unique crossing edge $B_hA_{h+1}$. But the three selected vertices $A_h,B_h,A_{h+1}$ form a triangle, impossible in an induced ladder.

Now take the greatest index $M$ of any putative induced $(k+2)$-rung ladder. Let $L=s\lfloor M/s\rfloor$. All indices from $L$ through $M$ give at most $2s$ vertices. If $L>0$, the preceding boundary $h=L-1$ permits at most one selected vertex before $L$ by the separator argument. If $L=0$ there are none. Therefore the ladder has at most $2s+1=2k+3$ vertices, strictly fewer than the required $2k+4$. This contradiction proves avoidance.

At $n=2N=2(k+1)t$ the proved lower bound evaluates to $(3k+4)t-3$, precisely the family inversion count. Equality holds for arbitrarily large $t$ at each fixed $k$, proving sharpness of the coefficient and additive constant, not merely asymptotic tightness. □

## Formal verification

* `VerkamaGeometry.lean`: attributed open-source previous geometry, exact inversion increments, and complete ear runs.
* `LadderChain.lean`: new recursive selected-point witnesses and terminal/fresh states.
* `LadderPersistence.lean`: entire-ladder persistence under a degree-two insertion.
* `LadderBound.lean`: arbitrary-$k$ budget induction.
* `LadderGraph.lean` and `LadderStandard.lean`: induced graph embeddings and conventional rail/rung adjacency.
* `Challenge.lean` and `Solution.lean`: exact comparator theorem. The Challenge imports only pinned Mathlib dependencies; the Solution imports the new chain.
* `LadderFamily.lean`, `LadderFamilyRun.lean`, `LadderFamilySeparator.lean`, `LadderFamilyCount.lean`: extremal permutation construction, exact edge formula, ear runs and exact inversion count.
* `LadderFamilyCuts.lean`, `LadderFamilyAvoid.lean`, `LadderFamilySharp.lean`, `LadderFamilyEquality.lean`: formal deletion-connectivity, triangle obstruction, separator exclusion, cardinality bound and exact equality.
* Selected results: `VerkamaGeneral.result` and `VerkamaGeneral.sharpness`.
