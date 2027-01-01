# Why (1, 5, 7, 1) cannot be a Cohen–Macaulay flag h-vector

This is the companion argument cited in the scope paragraph of [Quasi-flag face vectors need not be flag](paper.pdf). It concerns a single vector. It leaves the general h-vector questions open.

Suppose a flag complex that is Cohen–Macaulay over a field has h-polynomial $1+5x+7x^2+x^3$. Remove all cone vertices by taking their links. This preserves the h-polynomial, flagness and Cohen–Macaulayness. Write $d-1$ for the remaining dimension and $n$ for the number of vertices. Then $d\ge 3$ and $n=d+5$. Cohen–Macaulayness over a field implies purity and strong connectivity. The purity argument in [Constantinescu and Varbaro, Remark 5.5](https://arxiv.org/abs/1004.0170) gives $n\ge 2d$, so $d\le 5$. When $n=2d$, parts 2 and 3 of their Theorem 2.3 give Cohen–Macaulayness over every field.

For $d=5$ their Theorem 5.3 would realize the same coefficients as the face vector of a flag complex on five vertices. A graph with five vertices and seven edges contains at least two triangles. Indeed, the three missing edges each remove three of the ten possible triangles, and at least two missing edges meet, so at most eight triangles disappear. Flagness would fill both surviving triangles.

For $d=3,4$ the identity

$$\sum_{i=0}^d f_{i-1}x^i=(1+x)^d h\left(\frac{x}{1+x}\right)$$

gives face vectors $(1,8,20,14)$ and $(1,9,28,34,14)$ respectively. In either case the graph $H$ of missing edges has eight edges. It has no isolated vertices since a universal vertex of the original graph would be a cone vertex. Put $w=\sum_v\binom{\deg_H(v)}{2}$ and let $t$ count triangles of $H$. Inclusion-exclusion counts the triangles of the original graph as

$$\binom n3-8(n-2)+w-t.$$

Both face vectors force $w-t=6$. Each triangle of $H$ closes three different pairs of incident edges, so $3t\le w$ and $w\le9$. If $w=9$, every pair closes, so every component is complete. Three triangles in a union of cliques would require three separate triangles, already nine edges. Thus $w\le8$.

Since all degrees are positive and sum to 16,

$$w-(16-n)=\sum_v\binom{\deg_H(v)-1}{2}\ge 0.$$

For $n=8$ equality forces every degree to be two and $t=2$. Two triangle components would leave just two vertices for the other cycles, which is impossible.

For $n=9$ there are two cases.

- If $w=7$, all degrees are one or two, with exactly two leaves and one triangle. The remaining six vertices form a six-vertex path or the disjoint union of a four-cycle and an edge.
- If $w=8$, exactly one vertex has degree three, five have degree two and three are leaves. The two triangles cannot meet, since meeting in an edge would require two degree-three vertices and meeting only at a vertex would require degree four. They use all six non-leaves. One leaf attaches to the degree-three vertex and the other two form an edge.

In each case $H$ has only 12 independent four-sets. The triangle and six-vertex path give $3\cdot4$, since a six-vertex path has four independent triples. The triangle, four-cycle and edge give $3\cdot2\cdot2$. The triangle with a pendant leaf has two independent pairs, so together with the other triangle and edge it gives $2\cdot3\cdot2$. By flagness these count all four-vertex faces of the complex. The required number was 14, a contradiction.

Jaime Nistal directed the work. AI developed the argument and prepared this supplementary proof. The note supplies the missing explanation for an existing statement in the manuscript. It makes no new priority claim.
