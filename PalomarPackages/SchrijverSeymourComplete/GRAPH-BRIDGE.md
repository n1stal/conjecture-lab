# Graphic representation and vertex-connectivity bridge

Schrijver–Seymour, *Spanning Trees of Different Weights* (1990),
Conjectures 1.2–1.4 and the observation following Theorem 3.6.
Source: https://ir.cwi.nl/pub/1609/1609D.pdf
The graph reductions below are strictly kernel-checked. They are not
claimed as new discoveries: the graph-to-polygon-matroid implication
is explicitly cited as known by Schrijver and Seymour.

## Incidence representation

For a finite vertex type \(V\), finite labelled edge type \(E\),
and endpoints \(s,t:E\to V\), let \(G_A\) be the ordinary simple
shadow of the edges in \(A\subseteq E\) (discard loops, merge
parallel edges, but keep every original edge label in the matroid).
Over \(\mathbb Q\), assign the vector
\(v_e=\mathbf e_{s(e)}-\mathbf e_{t(e)}\).

For each connected component of \(G_A\), choose one root vertex.
The vectors \(\mathbf e_x-\mathbf e_{\mathrm{root}(x)}\) indexed
by all nonroot vertices are linearly independent: at coordinate x,
only its own vector contributes. Each such vector lies in the span
of \(v_e\) for \(e\in A\), by telescoping a walk to the component root.
Conversely each edge vector is a difference of two such root
vectors, with the common root canceling (a root's own vector is zero).
Thus the edge span has dimension
\[
 r(A)=|V|-c(G_A).
\]

Use the vector-independent sets of this family to construct an
actual Mathlib matroid. Augmentation follows from dimension:
if a larger independent set had no element augmenting a smaller
one, all its vectors would lie in the smaller span, a contradiction.
The matroid rank is the dimension of the indicated span, and the
ground set is all edge labels. Therefore independence is precisely
\[
 |A|+c(G_A)=|V|.
\]
This is the forest condition also for multigraphs, counting all
original labels (loops and parallel pairs cannot be independent).
If the ambient graph is connected, its bases are exactly spanning
trees, characterized by connectedness and \(|A|+1=|V|\).
To obtain the precise full-rank representation required by the
determinantal bound, choose a basis of the total incidence span
and express each edge vector in those coordinates. Linear
equivalences preserve every independent set; the resulting
family spans the entire coordinate space.

Lean: GraphIncidence.lean, GraphMatroid.lean. Exact main declarations
include incidenceSpan_rank_add, graphMatroid_rank_add,
graphMatroid_forest, graphMatroid_base_iff,
graphMatroid_matrixRepresents, reducedIncidence_span.

## Graph p-connectivity implies matroid p-connectivity

Let the ambient graph G be connected and vertex-p-connected.
Partition its edges into A and its complement B. Write c_A,c_B
for the numbers of components of the two edge subgraphs.
If both matroid ranks are deficient, both component counts
are at least two. The target is
\[
 r(A)+r(B)\ge r(E)+p-1,
\]
equivalently \(|V|+2-c_A-c_B\ge p\).

Construct a bipartite multigraph H: on one side are the A-components,
on the other the B-components; each original vertex x is an edge in H
joining its A-component and its B-component. H is connected, because
a walk in G produces a chain of shared component endpoints in H.
Choose a spanning tree T of H, using its incidence matroid just
constructed. T has \(c_A+c_B-1\) original-vertex edge labels.
No parallel duplicates occur in this tree, since identical ordered
endpoints give identical incidence vectors and contradict independence.

Both sides of this bipartite tree have at least two vertices,
so there is an edge whose two endpoints have degree at least two.
For an explicit proof, a simple path between two distinct left
vertices must start with two edges, giving a right vertex with
two neighbors. A simple path from this right vertex to another
right vertex must likewise start with two edges; its first left
neighbor has two neighbors and gives the desired edge.

Remove the original vertices corresponding to all H-edge labels
outside T and also the selected interior tree edge. The number
removed is exactly \(|V|- (c_A+c_B-2)=|V|+2-c_A-c_B\).
The selected interior edge is a bridge of T, and its endpoints
each have a surviving incident edge. The two original vertices
corresponding to those surviving incident edges cannot be reachable
in G after the deletion: each surviving original vertex corresponds
to an edge in T minus the bridge, and every surviving graph adjacency
identifies one of the two component endpoints of its incident edges.
A surviving walk would therefore connect the two ends of the
deleted bridge, impossible.

By vertex-p-connectivity, the deletion size is at least p.
This proves the source partition-rank inequality. The proof includes
arbitrary parallel edges and loops, and uses no external graph
connectivity theorem as an axiom.

Lean: ComponentIncidence.lean, GraphCut.lean. Final theorem
graphMatroid_pConnected. Standard axioms only.
