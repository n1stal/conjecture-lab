# One Horn disjunction per variable: an affirmative answer to Gowers' 2016 question

Private research note, 4 December 2026. Complete mathematical argument; four-module strict kernel proof and byte-identical isolated fresh replay now complete; not published. This addresses the explicitly posed restricted question, not unrestricted Frankl.

Primary source: Timothy Gowers, "FUNC3 — further strengthenings and variants", 13 February 2016, section "Natural questions that arise", https://gowers.wordpress.com/2016/02/13/func3-further-strengthenings-and-variants/. It asks whether Frankl's conjecture holds when each x is the antecedent of exactly one disjunction (x,B_x), where B_x is nonempty and the constraint is x in A implies A meets B_x.

## Theorem

Let V be any finite set and B_v⊆V for every v∈V. Write F={A⊆V: for every v∈A, A meets B_v}. If some member A is nonempty, then some v in the union of F has frequency at least |F|/2. Empty B_v and self-membership are allowed. In fact every inclusion-minimal nonempty valid set C satisfies

    sum_{v in C} |{A in F:v in A}| ≥ |C| |F| /2.

The family is union-closed: membership of v in a union is witnessed by a constituent whose outgoing neighbour remains in the union.

## Proof

Take C inclusion-minimal among the nonempty valid sets. If |C|=1 its unique vertex must have a loop in the directed graph v→B_v. Otherwise, for each x∈C, C−{x} is nonempty and invalid; hence some y∈C−{x} has no neighbour in C−{x}. Since C is valid, the only outgoing neighbour of y inside C is x. Choose one such y for each x. Different x have different chosen y. This is an injection of the finite set C into itself, hence a bijection. Thus EVERY y in C has exactly one outgoing neighbour g(y) in C, and g permutes C. This also proves the loop case. Equivalently C is the vertex set of a shortest induced directed cycle (within itself), but the proof needs neither shortest paths nor connectedness.

Fix any exterior trace U⊆V−C. For the inside mask T⊆C to give a valid row U∪T, the condition at a vertex y∈T is automatically met if B_y meets U. Otherwise it is precisely the implication y∈T ⇒ g(y)∈T. Call the latter vertices active and the family of all inside masks satisfying just these active implications L. The remaining conditions, at vertices of U, are monotone increasing in T. Therefore the actual feasible inside masks H form an upper ideal relative to L.

The graph of active edges is a disjoint union of directed paths and cycles, since it is a subgraph of the permutation g. On a path of length r vertices, a valid mask is any suffix, with size 0,1,...,r. On a cycle, it is empty or full. Thus under uniform L the restrictions to these components are independent, with mean half each component's size. Conditioning on H cannot reduce the mean size of any component: given the other component choices the allowed sizes form a terminal segment of this same linearly ordered list. (Empty H has zero contribution.) Consequently sum_{T∈H}|T|≥|C||H|/2. Sum this inequality over the disjoint exterior fibres and double-count incidences to conclude.

### Alternative finite proof, chosen for Lean without path/cycle or FKG dependency

1. The signed rank score s(T)=2|T|−|C| sums to zero on L by inclusion-exclusion over violated edges. For any subcollection of active edges with tails R, simultaneously violating requires R⊆T and T disjoint g(R). If R and g(R) intersect there are no such masks. Otherwise the two fixed sets have equal size (injective g), and complementing all free coordinates is an involution exchanging s and −s. This holds for the empty subcollection as well.

2. More generally, for ANY collection of implications x⇒y and any upper ideal H in its feasible masks L, each coordinate's frequency in H is at least that in L. To see it, take a pair (T,V) in (H omitting x)×(L containing x). Put D=T△V. Let K be the weak connected component of x in the implication graph restricted to D. Opposite membership differences cannot be joined by an implication in either direction, since one of the two masks would violate it. Hence every element of K lies in V−T. Swap all of K from V to T, obtaining T'=T∪K and V'=V−K. Both masks obey the implications: any edge crossing K must have its other endpoint outside D, where the original masks agree; the common membership ensures no new violation. Since T'⊇T, it belongs to H. D and K are unchanged by the swap, so the inverse is T=T'−K, V=V'∪K. This injects into (H containing x)×(L omitting x), giving the claimed frequency inequality by cross multiplication. Sum over x∈C and use the signed rank zero of L. The all-empty case of L is harmless (indeed ∅∈L).

All hypotheses are actual finite subsets and actual directed neighbour constraints. No assumption of graph symmetry, nonzero outgoing degree, or strongly connected original graph. Minimality eliminates sinks automatically; if only ∅ is valid the excluded trivial case occurs.

## Primary-source and priority audit (bounded, not exhaustive)

Gowers' 2016 original question explicitly uses exactly one disjunction on each antecedent; a comment search for 'one Horn clause' and 'cycle' in FUNC3 found related examples and several attempted Fourier arguments, but no exact solution to this question. Targeted searches for 'one clause' + Frankl + graph, 'single disjunction' + Frankl, and 'one Horn clause' + Gowers + cycle did not locate an exact proof. Lozin and Zamaraev, "Union-closed sets and Horn Boolean functions", JCTA 202 (2024), 105818, DOI 10.1016/j.jcta.2023.105818, https://wrap.warwick.ac.uk/id/eprint/180696/1/1-s2.0-S0097316523000869-main.pdf, treats submodular and double Horn functions; its quadratic implicant graph result is not the one-clause-per-variable restriction (which can have arbitrarily large disjunctions). Undirected edge-generated families are a known special class; our argument permits arbitrary directed graphs. A more extensive literature/comment review is warranted before claiming novelty.

Research by Jaime Nistal with substantial OpenAI Codex assistance. No external communications or submission made.
