# How many cliques does it take to make a 5-holed graph chordal?

## A counterexample on 21 vertices

A hole is an induced cycle on at least four vertices. Start with three disjoint induced pentagons A, B and D with no edges between them. The vertices in each pentagon are indexed from 0 to 4 in cyclic order. Add the six vertices in the order shown. Every row specifies all neighbours among earlier vertices.

| Vertex | Neighbours when added |
| --- | --- |
| p₂ | a₀, a₁, b₀, b₁ |
| q₂ | all of A and b₂, b₃, b₄ |
| r₂ | a₃, b₀, b₁, p₂ |
| p₃ | b₀, b₁, p₂, r₂, d₀, d₁ |
| q₃ | all of A and B, p₂, q₂, r₂, d₂, d₃, d₄ |
| r₃ | b₃, q₂, d₀, d₁, p₃ |

Each clique meets at most one pentagon because vertices in different pentagons are nonadjacent. After deleting two cliques, at least one pentagon survives intact. Its five vertices still induce a cycle, so the remaining graph is not chordal.

It remains to show that all holes have length five and no clique separates the graph. The following argument explains the construction. The [Lean proof](../../Proofs/Barbados.lean) checks these properties by a separate finite search.

## The extension step

Mark two nonempty cliques K and T in a connected graph H. Assume that no edge joins K to T, and that every induced path between them with interiors outside both has two edges. Assume also that H is 5-holed and has no clique cutset.

Take a new anticomplete pentagon with consecutive vertices 0 through 4. Add p adjacent to K and 0,1. Add q adjacent to H and 2,3,4. Add r adjacent to T and 0,1,p. These are precisely the two steps of the table above. Initially H is A with K = {a₀,a₁} and T = {a₃}. A clique can delete at most two consecutive vertices of A, so the remainder stays connected. The path condition holds because the only allowed internal vertices are a₂ and a₄, which are nonadjacent.

**Hole lengths.** Adding p creates no hole through p. Its neighbours on either side form a clique and the sides are disconnected before p is added.

Deleting q from a new hole through q would leave an induced path. Its nonadjacent endpoints must be neighbours of q and its internal vertices must belong to the triangle {p,0,1}. There can be at most two internal vertices. There cannot be just one, since the neighbours of p, 0 and 1 inside the neighbourhood of q form the cliques K, {4} and {2}, respectively. Hence the hole has length five. This is the path test in [Wu, Lemma 8.1](https://arxiv.org/abs/2612.22302v1).

The neighbours of r form two anticomplete cliques. Deleting r from a hole through r leaves an induced path from T to the triangle {p,0,1}. Its internal vertices avoid both cliques. If q occurs, it must come immediately after the endpoint in T. It sees every possible internal vertex and misses the other endpoint, so it must be followed by exactly one more internal vertex. If q is absent, the path stays in H until its last edge into p. Only the penultimate vertex can lie in K, since an earlier vertex in K would give a chord to p. By the path condition, the portion up to that vertex has two edges. In either case the path has three edges, giving a hole of length five.

**Clique deletions.** The part of any clique in H is a clique. Its deletion leaves H connected and nonempty, since it cannot contain both K and T. At most two consecutive vertices of the new pentagon can be removed, so its remainder is also connected and nonempty. If q survives, it joins them because 2,3,4 do not form a clique. Each surviving p or r attaches to at least one side, since it has neighbours on both anticomplete sides. If the clique contains q then p,r,0,1 all survive, forming a clique attached to the pentagon. At least one vertex of K or T also survives, joining that clique to H. This argument includes the empty deletion and proves connectivity.

**Repeating the step.** The new marked sets are {0,1,p,r} and {3,q}. They are anticomplete cliques. Outside their union the graph consists of H and two isolated vertices 2 and 4. A qualifying path ending at q has one internal vertex because q is adjacent to the entire remainder. A path ending at 3 also has one internal vertex, since it enters 3 through one of those isolated vertices. The same conditions hold after every step. Two steps already give the 21-vertex example.

## Why the number of deletions is exactly k

Starting from A, repeat the step k − 1 times. Each step adds eight vertices and another pentagon with no edges to the earlier pentagons. Thus the graph has 8k − 3 vertices. Any deletion set leaving a chordal graph meets each of these k pentagons. Taking one deleted vertex from each yields an independent set of size k. A clique contains at most one vertex of this set, so at least k cliques are needed.

For the matching upper bound, delete the initial K and each newly marked K. The initial pentagon becomes a three-vertex path. Each step leaves the previous remainder, the new path 2–3–4 and the vertex q adjacent to every vertex of both parts. A universal vertex lies on no induced cycle of length at least four. The two parts have no edges between them. The remainder is therefore chordal by induction.

## Why tree-independence stays at two

In a tree decomposition each vertex occurs in a nonempty connected subtree of bags and the endpoints of every edge occur together in some bag. The tree-independence number minimizes the largest size of an independent set in any bag.

Start with one bag containing the pentagon. Keep a distinguished bag containing K and T. On extending the graph, put q in every old bag. From the distinguished bag attach a path of three new bags in this order.

1. U contains K, T, p, q and r.
2. W contains the two new marked cliques {0,1,p,r} and {3,q}.
3. The last bag contains the new pentagon and q.

Use W as the next distinguished bag. The last bag combines the two leaves in the [paper](../../papers/five-holed-clique-deletion/paper.pdf). This union works because q misses only two adjacent vertices of the pentagon.

All old edges and all edges from q to the old graph are covered by old bags. Edges from p and r to the old graph are covered in U. The last two bags cover all edges among the eight new vertices. Only vertices in the previous distinguished bag extend from the old tree into U. The new vertex q occurs everywhere, p and r occur in U and W, and the pentagon vertices occur in the last bag and possibly W. Every occurrence set is connected.

Adding q to old bags preserves the bound of two. In U an independent set avoiding q takes at most one vertex from each of the cliques K ∪ {p} and T ∪ {r}. If it contains q it can take at most one of p and r and no old vertex. W is a union of two cliques. The pentagon has independence number two, and adding q to it preserves that bound.

Finally, suppose a tree decomposition had every bag a clique. Fix one of the pentagons. If a vertex of that pentagon occurs only in a leaf bag, both its cycle neighbours must be there too, contradicting their nonadjacency. Otherwise every pentagon vertex in the leaf also appears in its parent. We may discard the leaf without losing coverage of a cycle edge. Repeating leaves a single clique bag covering the pentagon, which is impossible. This proves the matching lower bound.

The [general Lean proof](../../Proofs/BarbadosFamily.lean) checks the construction, both deletion bounds and tree-independence for every positive k. The [finite Lean proof](../../Proofs/Barbados.lean) also checks the 21-vertex graph directly.
