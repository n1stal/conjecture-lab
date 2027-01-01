# Why two cliques cannot make this graph chordal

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

**Repeating the step.** The new marked sets are {0,1,p,r} and {3,q}. They are anticomplete cliques. Outside their union the graph consists of H and two isolated vertices 2 and 4. A qualifying path ending at q has one internal vertex because q is adjacent to the entire remainder. A path ending at 3 also has one internal vertex, since it enters 3 through one of those isolated vertices. Thus the step can be used a second time, proving the properties needed for the 21-vertex example.

See [the full paper](../../papers/five-holed-clique-deletion/paper.pdf) for the construction on 8k − 3 vertices and the tree decomposition. The Lean proof covers the answer to Problem 8 via the 21-vertex example.
