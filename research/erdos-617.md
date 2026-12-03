# Erdős Problem 617 — balanced edge colourings

**Prior work correction (3 December 2026).** Robert Sneiderman and OpenAI GPT-6.2 Astra’s [27 November 2026 cutoff manuscript](https://github.com/Robby955/erdos-617-fixed-cases/blob/cutoff-2026-11-27/cutoff/README.md) already establishes a stronger explicit cutoff, $r\ge 2^{143}$, with an [end-to-end Lean statement](https://github.com/Robby955/erdos-617-fixed-cases/blob/cutoff-2026-11-27/cutoff/proof/ThirdPruningCutoff.lean) and reports replay in three kernels. It reports fixed cases through $r=12$, including Winter/Kara and Terpstra’s contributions. Thus the eventual-$r$ theorem is **not new**; this notebook preserves an alternative candidate argument, not a new solved claim. The remaining finite interval is $13\le r<2^{143}$ according to that source. We have not independently replayed their complete proof.

**Research log: 2026-12-03.**

**Status: open in general; research in progress.** No complete solution or counterexample is claimed. The arguments below are mathematical derivations and proof sketches from an ongoing investigation; they have not been independently peer reviewed or formally verified in Lean. No priority or novelty claim is made for these partial observations.

## Problem and provenance

For every integer $r\ge3$, must every $r$-edge-colouring of $K_{r^2+1}$ have an $(r+1)$-vertex subset on which at least one colour is absent? Equivalently, can there be a partition of the edges into $r$ graphs $G_1,\ldots,G_r$ all satisfying $\alpha(G_i)\le r$?

Original source: P. Erdős and A. Gyárfás, [*Split and balanced colorings of complete graphs*](https://www.renyi.hu/~gyarfas/Cikkek/92_splitandbalanced.pdf), Discrete Mathematics **200** (1999), 79–86, Conjecture 1, p. 80. The original paper handles $r=3,4$; Xia and Szeider's [2026 preprint](https://arxiv.org/abs/2610.24484) treats $r=5$. The target here is the general statement, not another fixed value of $r$. [Problem catalogue](https://www.erdosproblems.com/617).

## Structural reductions

Assume for contradiction that such a balanced colouring exists. Write $e_j(U)$ for the number of colour-$j$ edges induced by $U$.

### 1. An all-subset edge budget

For $m=br+s$, $0\le s<r$, let $p_r(m)=r\binom b2+bs$. Turán's theorem gives $e_k(U)\ge p_r(m)$ for every colour $k$, since $\alpha(G_k[U])\le r$. Summing over the other $r-1$ colours gives the exact upper bound

$$e_j(U)\le \binom m2-(r-1)p_r(m).$$

In particular an $(r+t)$-set, $1\le t\le r$, must contain at least $t(r-1)$ edges of colours other than $j$.

Fix an inclusion-minimal subset $W$ with $|W|>r\alpha(G_j[W])$, and put $a=\alpha(G_j[W])$. Minimality implies $|W|=ar+1$. For $v\in W$, its nonclosed neighbourhood in $W$ has independence number at most $a-1$, hence has at most $(a-1)r$ vertices. Consequently $\delta(G_j[W])\ge r$. If $a<r$, then $W$ contains no colour-$j$ clique of order $r$: removing such a clique leaves a colour-$j$ independent $a$-set by minimality, and each outside vertex can have at most one neighbour in the clique by the $(r+1)$-set edge budget. Some clique vertex avoids all $a$ vertices, a contradiction.

### 2. Small minimal cores excluded asymptotically

**Claim.** In a sequence of hypothetical balanced colourings with $r\to\infty$, no inclusion-minimal witness $W$ as above can have $a=o(\sqrt r)$.

Proof sketch: another colour on $W$ has edge count within $O(a^2)$ of its Turán minimum, because $\delta(G_j[W])\ge r$ and the edge counts sum to $\binom{|W|}{2}$. Apply [Füredi's quantitative stability theorem](https://arxiv.org/abs/1501.03129) to that colour's complement: there are $q=r-O(a^2)$ disjoint size-$a$ monochromatic cliques in that other colour. These are independent rows in colour $j$. Every pair of rows has at least $a$ colour-$j$ edges, and every outside vertex has a colour-$j$ neighbour in every row. With $h=r-q$, the row-pair, row-to-remainder, and Turán remainder lower bounds sum to exactly $a\binom r2+r$. The all-subset upper bound in reduction 1 leaves only $O(a^2r)$ surplus. Therefore some row has only $O(a^2)$ excess neighbour incidences beyond one neighbour per outside vertex.

Using that row as an anchor, its $a$ single-neighbour classes are genuine colour-$j$ cliques (otherwise replace one anchor vertex by two independent private neighbours). Each has size at most $r$; their sum of deficits from size $r$ is $D=O(a^2)=o(r)$. They have $D+1$ leftover vertices. The sum of colour-$j$ cross edges between these cliques is at most $\binom a2r+D^2/2=o(r^2)$ by the edge budget.

Remove the $o(r)$ clique vertices having at least $r/8$ neighbours in some other clique. Then absorb leftover vertices having only one such substantial attachment into that clique: if they missed even one clique vertex, one could select independent representatives in every other clique avoiding both vertices, by the union bound on the $o(r^2)$ cross edges, yielding an independent $(a+1)$-set. Zero substantial attachments are excluded by the same argument. After this cleaning, every residual vertex has two distinct substantial attachments, and one must miss only $o(r)$ vertices of its target clique (again by the union bound on cross edges). Thus designate two endpoints for each residual vertex, whose combined missed-neighbour count is at most $(7/8+o(1))r$.

Choose a minimal subset of clique labels on which these designated pairs outnumber the total deficit, and select exactly $B=\sum d_i+1$ internal pairs. If $g_i$ is the number of incident pairs at label $i$, minimality gives $g_i>d_i$. The clique and its incident vertices require at least $(r-1)(g_i-d_i)$ non-$j$ edges. Summing over labels, the required total is $(r-1)(B+1)$, whereas the missed-neighbour bounds and at most $O(B^2)$ edges between residual vertices give only $(7/8+o(1))rB$. Since $B=o(r)$, contradiction.

### 3. A global sparsest-colour budget

Choose a sparsest colour $j$, so $2e_j(V)\le r(r^2+1)$. A minimal witness $W$ in this colour must be proper: if $W=V$, then its minimum degree and edge budget make it $r$-regular; Brooks' theorem gives an $r$-colouring because no component is $K_{r+1}$ (and $r\ge3$), yielding an independent $(r+1)$-set.

Put $R=V\setminus W$, $b=r-a$, so $|R|=br$. We obtain

$$2e_j(R)+2e_j(W,R)\ge br(r-1),\qquad 2e_j(W)-r|W|\le br.$$

Indeed, let $c_v=d_j(v,W)$ and $d_v=d_j(v,R)$ for $v\in R$. An independent $I\subseteq R$ of size $k>b$ must have at least $r(k-b)+1$ distinct neighbours in $W$, by applying Hall minimality to the vertices of $W$ avoiding $I$. Consequently every independent set in $R$ has total weight at most $b$ for weights $\max(0,1-c_v/r)$. The weighted Caro–Wei inequality gives

$$\sum_{v\in R}\frac{\max(0,1-c_v/r)}{d_v+1}\le b.$$

The pointwise bound $\max(0,1-c/r)/x\ge 2/r-(x+2c)/r^2$ for $x>0,c\ge0$ follows by multiplying through: for $c\le r$ the difference is $(r-x)^2+c(2x-r)\ge0$, and for $c>r$ the right side is negative. Summing with $x=d_v+1$ proves the two displayed edge budgets.

In particular the weights $w_v=d_j^W(v)-r+1$ satisfy $\sum_{v\in W}w_v\le r^2+1$. Any independent set $S\subset W$ with $\sum_{v\in S}w_v\le r$ extends to an independent $a$-set, since deleting its closed neighbourhood leaves more than $(a-|S|-1)r$ vertices. This is a possible route to selecting a maximum independent anchor with few ambiguous neighbour incidences.

## Remaining gap and next steps

- The sparsest-colour conditions alone are insufficient; a single graph can satisfy the independence-number cap, sparse-edge bound, and the bare $(r+1)$-set edge condition without satisfying the desired conclusion. The full simultaneous colour budgets are essential.
- The small-core argument does not cover $a$ of order $\sqrt r$ or larger. The principal difficulty is a mixture of large-deficit clique classes, repeated two-anchor attachments, and many intermediate deficits. Local orientation or absorption arguments can run out of exact capacity.
- The next objective is to use the global weight bound and attachment constraints to transfer enough vertices into the high-deficit classes, or to construct a low-weight maximum independent anchor that forces a smaller forbidden core. This is an unresolved step, not a proof of the conjecture.

---

## 3 December 2026: a constraint on clique packings

**Status: open.** This is a working mathematical argument about a hypothetical counterexample, not a proof of Erdős #617. The argument below has not been independently formalized.

Write $W$ for a smallest-by-inclusion set in a sparsest colour graph with $|W|>r\alpha(W)$, and put $a=\alpha(W)$. Then $|W|=ar+1$. Along a sequence with $a/r$ bounded away from zero, the following conditional obstruction rules out one particularly efficient arrangement: **$W$ cannot be partitioned into $a+1$ monochromatic cliques of any sizes.** If $a/r$ stays bounded away from both zero and one, an $(a+1)$-clique packing must leave a positive fraction of $r$ vertices uncovered. The latter is a statement at scale $r$, not at scale $|W|$.

Here is the counting idea. A clique of order $r-d$, with $d=o(r)$, can have at most $(1+o(1))d$ outside vertices adjacent in this colour to all but $o(r)$ of its vertices. Indeed, adjoining $t>d$ outsiders forces at least $(t-d)(r-1)$ edges of other colours as long as the union has at most $2r$ vertices. If all $t$ outsiders are nearly complete to the clique, they cannot supply that many edges once $t$ exceeds $d$ by a fixed proportion. Randomly choosing representatives in the smaller parts then tests whether one vertex can be chosen from *every* part with no edge of the selected colour. When a single small part uses up almost all the outside capacity, a missed edge in one of the nearly full parts gives a second choice that cannot also be blocked.

A separate structural observation narrows what a packing argument must handle. Remove the vertices whose degree in $W$ exceeds $r-1$ by more than $r/100$. Only $O(r)$ are removed under the sparsest-colour edge bound. In the remaining graph, distinct maximal cliques larger than $0.9r$ are disjoint: two nonadjacent remaining vertices have at most $2r/100$ common neighbours, while two overlapping cliques this large would have to share many more. The local clique-size estimate then leaves only $O(r)$ vertices outside the cliques, counting the removed vertices too. Thus there are $a-h$ such cliques with $h$ bounded independently of $r$.

**What is missing:** an $(a-h)$-clique packing with $O(r)$ leftover vertices is not an $(a+1)$-clique packing. The leftover vertices may interact with many cliques. The conditional obstruction does not rule out such configurations or settle the original colouring question.

---

## 3 December 2026: eventual-r proof candidate

[Read the complete working argument](erdos-617-eventual-r-working-proof.md). The proof proposes that the conjecture holds for all sufficiently large $r$; independent mathematical AI scrutiny found no fatal gap. It supplies neither a certified threshold nor the remaining finite cases. This is not Lean-verified or a claim that #617 is solved. The finite problem remains active.

### 3 December 2026: nearly complete incidence grids

A hypothetical counterexample would contain r²−O(r) actual near-full monochromatic cliques, assembled in all r directions with O(r²) total erased vertex-direction incidences. The [conditional near-net argument](erdos-617-near-net-20261203.md) is mathematically checked but not Lean-certified; it does not turn the r²+1 partial words into a complete affine plane or supply the remaining finite contradiction. Prior fixed-parameter work: [Robert Sneiderman’s July 2026 manuscript](https://github.com/Robby955/erdos-617-fixed-cases/blob/main/r7-r8/main.tex) claims computer-assisted r=7,8, not externally reviewed; separately treated r=6 also predates our independent structural exclusion. No fixed-case priority claim.
