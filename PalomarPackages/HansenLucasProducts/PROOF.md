# Infinite counterexamples to Hansen–Lucas Conjecture 23 and the maximum-product claim in Conjecture 22

Jaime Nistal (research direction), Codex (AI-assisted proof).

Pierre Hansen and Claire Lucas, *Bounds and conjectures for the signless Laplacian index of graphs*, Linear Algebra and its Applications **432** (2010), 3319–3336, propose two maximizer statements in the final sentences of Conjectures 22 and 23 (p.3329). For a connected graph G, let q1 denote its largest signless Laplacian eigenvalue, let Π denote the minimum over vertices of their average distance to the other vertices (proximity), and let ρ denote the corresponding maximum (remoteness). For a kite Ki(n,k), join one endpoint of a path on n−k extra vertices to one vertex of a k-clique.

The proposed maximizer of q1Π for n≥14 is Ki(n,floor(n/2)); the proposed maximizer of q1ρ for n≥10 is a kite with clique size floor(n/2)+2 or floor(n/2)+3. We refute both statements by strict inequalities at every order n=10N, N≥100. We additionally refute the proposed lower bound (18) of Conjecture 23 on a different infinite family. We do not address the separate finite-order inequality in Conjecture 22.

## Two basic estimates for a kite

Number the vertices 0,...,n−1, with 0,...,k−1 forming the clique and k−1,...,n−1 forming the attached path. Let r=k−1 denote the root and m=n−k be the tail length.

The maximum degree is at most k for k≥2. The signless Laplacian quadratic form is the sum of (x_u+x_v)^2 over unordered edges. Applying (x_u+x_v)^2≤2(x_u²+x_v²) to each edge gives q1≤2k. Taking x to be 1 on the clique and 0 elsewhere gives q1≥2(k−1). Thus

$$
2(k-1)\le q_1(Ki(n,k))\le 2k.
$$

To compute distances, give vertex i the coordinate x_i=max(i−r,0), and a label that is i+1 if i<r and zero otherwise. The distance between i and j is

$$
d(i,j)=|x_i-x_j|+\boldsymbol 1\{\text{labels of }i,j\text{ differ}\}.
$$

Both summands satisfy the triangle inequality, and their sum equals 1 on every graph edge. Hence it is at most the length of any walk joining i,j. The consecutive path from a tail vertex to the root, at most one clique edge, and the appropriate consecutive path give equality. In Lean, distance_fidelity constructs a walk of exactly this length and proves that no shorter walk exists.

If vertex i has coordinate x, its total distance to all vertices (including itself, whose distance is zero) is exactly

$$
D(i)=kx+\frac{x(x-1)}2+\frac{(m-x)(m-x+1)}2+\ell_i,
\qquad
\ell_i=\begin{cases}n-1&i<r,\\r&i\ge r.\end{cases}
$$

There are k vertices at coordinate zero, and the tail coordinates are 1,...,m. Splitting their absolute distances at x gives the two triangular sums. The label differs from all but itself when i is a non-root clique vertex; otherwise it differs from precisely the r non-root clique labels.

In particular, for every vertex i, using 0≤x≤m and ℓ_i≤n,

$$
D(i)\le km+\frac{m(m+1)}2+n.
$$

At the tail endpoint, dropping the nonnegative label contribution yields
D(n−1)≥km+m(m−1)/2. At the root, D(r)=m(m+1)/2+r.

## Disproof of the maximum-proximity product claim

Let n=10N. For the prescribed kite k=5N, evaluation at the root gives

$$
(n-1)\Pi(Ki(10N,5N))\le\frac{25}2N^2+\frac{15}2N-1.
$$

Its q1 is at most 10N. For the challenger k=4N and m=6N, every vertex has total distance at least

$$
\begin{aligned}
D(i)&\ge x^2-(2N+1)x+18N^2+7N-1\\
&= (x-N-1/2)^2+17N^2+6N-5/4\\
&\ge17N^2+6N-5/4.
\end{aligned}
$$

Here ℓ_i≥k−1; completing the square is valid for every real x and hence for the actual integer coordinates. The challenger q1 is at least 8N−2. Multiplying both bounds by the common positive factor n−1, the strict difference between challenger lower bound and prescribed upper bound is

$$
(8N-2)(17N^2+6N-5/4)
-10N(25N^2/2+15N/2-1)
=11N^3-61N^2-12N+5/2>0.
$$

For N≥100, substitute N=100+u. All coefficients of the resulting polynomial are positive (including the constant), so the inequality follows for u≥0.

Therefore Ki(10N,4N) strictly beats Ki(10N,5N) in q1Π for every N≥100.

## Disproof of the maximum-remoteness product claim

Again n=10N. Write d=2 or 3 and k=5N+d for the two proposed maximizers; their tail length is 5N−d. The universal upper bound on total distance and q1≤2k give

$$
(n-1)q_1\rho\le 2(5N+d)
\left[(5N+d)(5N-d)+\frac{(5N-d)(5N-d+1)}2+10N\right].
$$

Choose the challenger k=6N and m=4N. At the tail endpoint its total distance is at least 32N²−2N, and q1≥12N−2. Consequently its (n−1)q1ρ is at least

$$
(12N-2)(32N^2-2N).
$$

Subtracting the prescribed upper bound from the challenger lower bound gives, for d=2 and d=3 respectively,

$$
9N^3-263N^2+24N+12,\qquad
9N^3-288N^2+79N+36.
$$

Both are strictly positive for N≥100: once again expansion in u=N−100 has all positive coefficients. This proves that one challenger strictly beats **both** prescribed alternatives for every such order.

## Disproof of inequality (18) in Conjecture 23

The other substantive assertion of Conjecture 23 states a lower bound for q1+ρ, equal to the cycle value. At even order n the bound is 4+n²/[4(n−1)]. This too is false for infinitely many orders, and fails by a growing rather than a rounding-sized amount.

Let G be the rook graph on vertices (i,j) with 0≤i,j<m and edges between distinct vertices sharing exactly one coordinate. It is a connected simple graph of order m². Any two vertices differ in at most two coordinates and are connected by a walk of that length, while each step changes exactly one coordinate. Thus every distance is at most two. The maximum degree is 2(m−1)≤2m, so the signless quadratic form gives q1≤4m. For m≥2, the average distance from any vertex is at most 2m²/(m²−1)≤3, so ρ≤3.

Take m=2N, N≥9. The order n=4N² is even and at least four. We obtain

$$
q_1(G)+\rho(G)\le 8N+3<4+N^2\le4+\frac{n^2}{4(n-1)}.
$$

The middle strict inequality follows from N²−8N+1=(N−9)²+10(N−9)+10>0. The final inequality is n²/[4(n−1)]≥n/4=N². Lean verifies the actual graph adjacency, shortest-path model, graph order, signless energy bound, normalized remoteness and all inequalities for every N≥9; the selected theorem is HL.conjecture23_sum_counterexamples. This strict violation refutes (18), not merely its proposed equality characterization.

Together with the strict product counterexamples above, both substantive assertions of Conjecture 23 are false.

## Verification and scope

The Lean development proves the actual graph distance characterization, finite sums, signless Laplacian variational bounds, positive denominators, and exact rational inequalities. It does not rely on numerical eigenvalue approximations. The selected theorems are HL.conjecture22_product_counterexamples, HL.conjecture23_product_counterexamples and HL.conjecture23_sum_counterexamples. The original assertions are universal, so these infinite families disprove their complete maximizer claims. They do not determine the global maximizers.

Source: [Hansen–Lucas, Conjectures 22–23](https://www.sciencedirect.com/science/article/pii/S0024379510000406/pdf#page=11). The authors' separate ratio conjecture (Conjecture 25, final sentence) has an independent companion disproof; the signless Laplacian degree-bound modules here are reused from that development.
