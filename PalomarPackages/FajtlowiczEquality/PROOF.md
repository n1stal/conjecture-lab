# Equality in Fajtlowicz's independence number bound

## Exact source and statement

Fajtlowicz (1978; extreme cases investigated in Combinatorica 4 (1984), 35–38, DOI 10.1007/BF02579154) proves
\[
\alpha(G)\ge \frac{2n}{\Delta(G)+\omega(G)+1}.
\]
Abiad–Kumar–Pragada arXiv:2609.00210v1 p.21 §7 explicitly pose a full characterization of the equality cases, citing Remark 3.2 (p.15). This is distinct from the already proved localized Caro–Wei inequality and their equality reduction to regular tight components.

**Claim.** A nonempty finite simple graph G attains equality if and only if either:
1. G is a disjoint union of complete graphs all of one common order; or
2. there exist positive integers w and N, with N>2w, such that every connected component is the complement of an N-vertex triangle-free w-regular graph F satisfying α(F)=w.

In (2) the complements of the F are connected automatically (see below); they need not be isomorphic to one another. In particular, every connected tight graph is complete or has independence number two. This classifies the equality graph globally in terms of the previously known regular triangle-free family with degree equal to its independence number. It is not a claim to classify all such triangle-free graphs into a finite list.

## 1. Counting and private cliques

Let k=α(G), d=Δ(G), w=ω(G), and choose any maximum independent set U. Every outside vertex has at least one neighbor in U; let X_u be the set of outside vertices adjacent to u alone in U. X_u∪{u}=C_u is a clique, since otherwise two nonadjacent X_u vertices replace u in U. Thus |C_u|≤w.

Counting incident edges gives
\[
 kd\ge\sum_{u\in U}\deg(u)
 \ge\sum_u|X_u|+2(n-k-\sum_u|X_u|)
 =2n-2k-\sum_u|X_u|
 \ge2n-k(w+1).
\]
Equality in the Fajtlowicz bound implies equality throughout, for **every** maximum independent set U. Consequently:
- every u∈U has degree d;
- all C_u have size w;
- every vertex outside U has either one or exactly two neighbors in U.

Write X_uv for the set of vertices having precisely two such neighbors, u,v. The C_u and X_uv form a partition. Every vertex lies in some maximum independent set: a private vertex x∈C_u can replace u; for a∈X_uv, there is an x∈C_u nonadjacent to a, since a cannot be adjacent to the whole w-clique C_u. Replace u,v by x,a; the pair is independent and nonadjacent to the untouched U. Thus G is d-regular, and all vertices belong to a w-clique (in the new maximum independent set their private clique has exactly w vertices).

This elementary counting supplies the same necessary equality conditions as the stronger 2026 theorem, and does not assume that theorem.

## 2. The induced pair blocks

For distinct u,v∈U put s_uv=|X_uv| and define H_uv=G[C_u ∪ C_v ∪ X_uv], its pair block. Vertices there have no neighbors among U\{u,v}. Thus α(H_uv)=2: the anchors are independent; any independent triple combines with the other k−2 anchors to exceed k.

Let F_uv be the complement of H_uv. It is triangle-free. For every edge xy of F_uv, the independent pair x,y of H_uv combines with U\{u,v} to form a maximum independent set. The vertices private to x in this new maximum set all belong to H_uv: every other outside vertex has a neighbor among the retained original anchors. In F_uv, triangle-freeness makes the neighbors of y other than x exactly those private vertices: they are nonadjacent to y in H_uv but adjacent to x. Hence deg_F(y)−1=w−1, and symmetrically deg_F(x)=w. Every nonisolated F_uv vertex has degree w. An isolated vertex is impossible: take an edge endpoint, whose w neighbors are independent in F_uv, and adjoin the isolated vertex. That would give a clique of G of size w+1. Thus F_uv is w-regular and α(F_uv)=w, the lower bound attained by any vertex neighborhood, upper by ω(G)=w.

If s_uv=0, F_uv has exactly 2w vertices, with disjoint independent sets C_u,C_v of size w. Its w-regularity forces every possible cross edge, hence H_uv is the disjoint union of C_u and C_v (no cross edges).

If s=s_uv>0, choose a∈X_uv. Let A=N_F(a)∩C_u, B=N_F(a)∩C_v, and D=N_F(a)∩X_uv. Both A and B are nonempty: otherwise a could be adjoined to the independent set C_u or C_v in F, contradicting α(F)=w. The three sets partition its neighborhood, so |A|+|B|+|D|=w.

For any x∈A, x has no F-neighbor in C_u because C_u is F-independent. Triangle-freeness forbids x from being adjacent in F to any other neighbor of a, in particular all of B and D. Thus its w neighbors lie in (C_v\B)∪(X_uv\D), giving w≤(w−|B|)+(s−|D|), or |B|+|D|≤s. The symmetric argument with a vertex in B gives |A|+|D|≤s. Adding them and using the degree of a proves
\[
 w=|A|+|B|+|D|\le2s-|D|\le 2s. \tag{1}
\]
This avoids any use of the shortest odd cycle or an external triangle-free minimum-degree theorem.

## 3. Support structure and balanced pair sizes

No vertex x∈C_l is adjacent to a∈X_uv when l is distinct from u,v. For x=l this is the defining condition. Otherwise replacing l by x in U would give a maximum independent set with a adjacent to all u,v,x, impossible.

Likewise vertices a∈X_uv and b∈X_lm have no edge when {u,v} and {l,m} are disjoint. Choose x∈C_u nonadjacent to a and replace u,v by x,a in U. An edge ab would give b three neighbors l,m,a in a maximum independent set.

Fix three distinct anchors u,v,w0 (write w0 so as not to confuse it with the integer clique size w) and a∈X_uv. Choose x∈C_u nonadjacent to a, necessarily x≠u. Replacing u with x alone gives a maximum set U_1. The closed private clique of w0 in U_1 is exactly:
- C_{w0} minus its vertices adjacent to x;
- the vertices of X_{u,w0} nonadjacent to x.

No other vertices are adjacent to w0 and free of other fixed anchors. Its size w gives
\[
|N(x)\cap C_{w0}|=|\{b\in X_{u,w0}: b\not\sim x\}|. \tag{2}
\]
Replace u,v with x,a instead, giving maximum U_2. The closed private clique of w0 now consists exactly of:
- the same C_{w0} vertices (a has no edges to C_{w0});
- X_{u,w0} vertices nonadjacent to both x and a;
- X_{v,w0} vertices nonadjacent to a (automatically nonadjacent x by the support-disjoint fact).
Comparing its size w with (2) yields
\[
|\{b\in X_{u,w0}: b\not\sim x,\ b\sim a\}|
=|\{b\in X_{v,w0}: b\not\sim a\}|.
\]
Whenever b∈X_{u,w0} is adjacent to a, it is nonadjacent to x; otherwise b would have three neighbors w0,a,x in U_2. The left side is therefore |N(a)∩X_{u,w0}|. Consequently
\[
|N(a)\cap X_{u,w0}|+|N(a)\cap X_{v,w0}|=s_{v,w0}.
\]
Interchange u,v and choose the analogous private vertex in C_v. We obtain
\[
s_{u,w0}=s_{v,w0},\qquad
|N(a)\cap X_{u,w0}|+|N(a)\cap X_{v,w0}|=s_{u,w0}. \tag{3}
\]

Define the anchor graph on U with an edge uv exactly when s_uv>0. Equation (3) says adjacent anchors have identical neighbors outside themselves, so each component is complete (a length-two path has adjacent endpoints; induct along paths). In components of size at least three, (3) also makes all positive pair sizes there equal, since all three edge sizes on each triangle coincide. Connectedness of G implies connectedness of the anchor graph: otherwise its components partition the C and X classes into nonempty groups, and the preceding disjoint-support facts and the s_uv=0 pair block result prohibit every cross edge between groups.

Thus from now on assume G connected and k≥3. The anchor graph is complete and all pair sizes equal a positive integer s, satisfying 2s≥w by (1). Equation (3) says that every a∈X_uv has exactly s neighbors in X_{u,z}∪X_{v,z} for each third anchor z.

## 4. Shared types and clique capacity

For a∈X_uv define its two nonempty type subsets
\[
A_u(a)=C_u\setminus N_G(a),\qquad A_v(a)=C_v\setminus N_G(a).
\]
Neither contains its corresponding anchor. They are nonempty since C_u,C_v are maximum cliques. From the w-regular pair complement F_uv,
\[
|A_u(a)|+|A_v(a)|\le w, \tag{4}
\]
because those are two disjoint subsets of its F_uv-neighborhood.

For a∈X_uv, b∈X_uz with distinct u,v,z, we claim
\[
a\sim b \iff A_u(a)=A_u(b)
\iff A_u(a)\cap A_u(b)\ne\varnothing . \tag{5}
\]
If a∼b, choose any x∈A_u(a). Replacing u,v in U by x,a gives a maximum set. Vertex b already sees z,a, so it cannot see x. Thus A_u(a)⊆A_u(b), and symmetry gives equality. If the types intersect but a,b are nonadjacent, choose x in their intersection and replace u,v,z by x,a,b. This is a maximum independent set: the three replacements are independent and have no edges to the untouched anchors. Now u itself sees all three x,a,b (x≠u and lies in its private clique), impossible. Hence intersection implies adjacency, and equality implies intersection since types are nonempty.

Within one pair group, all vertices sharing a fixed type A at u form a clique: otherwise a,b together with x∈A would form an independent triple in H_uv. Across groups with the same type, (5) gives all cross edges. Consequently, for a fixed nonempty subset A of C_u, all vertices from every X_uv incident to u with type exactly A form a clique; moreover they are joined to the clique C_u\A. Since ω(G)=w, their total number is at most |A|:
\[
\sum_{v\ne u} |\{a\in X_{uv}: A_u(a)=A\}|\le |A|. \tag{6}
\]
This is the capacity inequality.

## 5. At most two anchors in each connected tight graph

Fix any three distinct anchors u,v,z. Suppose some a∈X_uv has a type A_u(a) absent from X_uz. By (5), it has no X_uz neighbors, so by (3) it is adjacent to all s vertices of X_vz. By (5) again all of those vertices have the common type A_v(a) at v. Let m≥1 be the number of vertices in X_uv with that type at v. The capacity bound (6) gives
\[
|A_v(a)|\ge s+m.
\]
Choose any b∈X_vz. It has exactly m neighbors in X_uv, hence s−m neighbors in X_uz by (3). At z, these s−m neighbors and b itself share type A_z(b); (6) gives
\[
|A_z(b)|\ge s-m+1.
\]
Equation (4) in the pair block H_vz now yields
\[
w\ge |A_v(b)|+|A_z(b)|
=|A_v(a)|+|A_z(b)|\ge 2s+1,
\]
contrary to 2s≥w. Importantly, this argument applies to every triple of distinct anchors and does not require k=3.
Thus every type occurring at an anchor u occurs in every other pair group incident to u. Two distinct types at u are disjoint even if initially represented in the same group: choose a representative of one in a different group and apply (5). Every occurring type avoids u. Summing (6) over the pairwise disjoint types yields
\[
(k-1)s=\sum_{v\ne u}|X_{uv}|\le |C_u\setminus\{u\}|=w-1.
\]
Since k≥3, the left side is at least 2s≥w, a contradiction.

We have proved k≤2 whenever a nonempty tight graph is connected.

## 6. Final exact classification

A connected tight graph with α=1 is complete. With α=2, its complement is triangle-free, and regularity plus equality yield degree w, because 2(d+w+1)=2n gives d=n−w−1. Its independence number is w by definition. If n=2w, the complement F is complete bipartite (any edge endpoints have independent disjoint neighborhoods of size w partitioning V, and regularity forces all cross edges), so G would be disconnected. Therefore n>2w. Conversely, if F is triangle-free w-regular with α(F)=w and n>2w, then H=complement F has α(H)=2 (F has an edge because w≥1), ω(H)=w, Δ(H)=n−w−1, and attains equality. H must be connected: if disconnected with α(H)=2, it consists of two complete components, each of size w if regular; then n=2w, a contradiction. Alternatively, disconnected complement means a complete join in F, triangle-freeness forces two independent parts and regularity makes them equal.

For global tight G, partition into connected components H_i. Each component has maximum degree at most d and clique number at most w, and the above elementary counting bound for H_i gives
\[
\alpha(G)=\sum_i\alpha(H_i)
\ge\sum_i\frac{2|V(H_i)|}{\Delta(H_i)+\omega(H_i)+1}
\ge\frac{2n}{d+w+1}.
\]
Equality forces every component tight and each Δ(H_i)+ω(H_i)=d+w, hence Δ(H_i)=d and ω(H_i)=w. Our connected classification applies. A clique component would give d=w−1; a nonclique component must have order d+w+1>2w and therefore d>w−1. So the two cases cannot mix. In the first case all clique components have size w. In the second every component is the complement of a triangle-free w-regular F with α(F)=w and common order d+w+1>2w. The converse follows by summing local equality in either family, using the common parameters. □

## Priority and scope

- Exact source https://arxiv.org/pdf/2609.00210v1 p.15 Remark3.2 lists the complete, C5, Clebsch complement, complements of regular triangle-free graphs with degree equal to independence number, and their closed blowups as examples; p.21 explicitly asks for the equality characterization.
- Fajtlowicz's 1984 original abstract says some extreme cases are discussed; full text not yet obtained. DOI https://doi.org/10.1007/BF02579154. Must audit its exact scope before public novelty claim.
- Hou–Wang arXiv:2611.27126v1 Nov20 proves stronger independence bound in a different parameter range, not an equality classification for Fajtlowicz.
- Henning–Löwenstein–Southey–Yeo EJC21(1) P1.38 (2014) obtains stronger local clique-degree bounds but neither classifies Fajtlowicz's equality nor proves the present connected α≤2 result.
- The pair-size/type-capacity proof is entirely elementary finite combinatorics, no reliance on the 2026 Abiad equality theorem or any odd-cycle theorem. The complete theorem is Lean kernel checked; independent mathematical review remains desirable. Numeric triple scout ω=3,s=2 gives no valid examples, not used in proof.
