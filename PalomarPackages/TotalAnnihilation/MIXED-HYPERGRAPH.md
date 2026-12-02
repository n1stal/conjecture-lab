# A weighted transversal bound for nonuniform hypergraphs

This is an elementary prerequisite for the total-domination work, not a novelty claim. Finite labeled hyperedges can repeat. For a nonempty edge (K), write (c(K)=4) if (|K|=1), (2) if (|K|=2), and (1) otherwise. We prove that a finite hypergraph with ground set (S) admits a transversal (T) satisfying

```
6 |T| ≤ 2 |S| + ∑_{i∈A} c(H_i).
```

Induct on the number of edges. If a vertex belongs to edges of total weight at least 4, select it, delete it and those edges, and recurse. Potential decreases by at least 6.

Otherwise there are no singleton edges. If an edge is a pair ({x,y}), each endpoint belongs to at most one additional edge, which must have cardinality at least three. Choose (x) with an additional edge if either endpoint has one. Delete (x,y) from the ground set, delete all labels whose edges contain (x), and shrink every surviving edge by deleting (y). No resulting edge becomes empty or a singleton. If (x) has an additional edge, the total removed edge weight is at least three, while shrinking the one possible surviving edge containing (y) increases weight by at most one. Otherwise (y) has no additional edge; the pair weight two is removed and no surviving edge shrinks. In either case potential loss is at least (4+2=6). Recurse and include (x).

Finally suppose no pair exists. All edges have size at least three and every vertex belongs to at most three edges. Double counting gives (|A|≤|S|). Truncate each edge to a triple. The classical Chvátal–McDiarmid–Tuza transversal theorem gives (4|T|≤|S|+|A|), hence (6|T|≤2|S|+|A|), as required. That theorem is also proved without external assumptions here via finite peeling and even cycles. See also Archdeacon et al., *Some remarks on domination*, J. Graph Theory 46 (2004), 207–210, DOI 10.1002/jgt.20000.

## Lean implementation

- TDEvenCycle.lean: finite symmetric loopless relation of minimum degree three has even cycle, via a longest path.
- TDTriple.lean: exact induction/peeling.
- TDTripleCycle.lean: remove the links and even cycle labels, select alternating links.
- TDTripleMain.lean: triple-cover by case split (large incidence, isolated-edge or pair deletion, dual simple cubic graph).
- TDMinThree.lean: neighborhood application.
- TDMixed.lean: edge weights, high-incidence removal, double-counting and no-pair fallback.
- TDMixedPair.lean: exact mixed-size pair deletion and cost.
- TDMixedMain.lean: full weighted theorem.

All output declarations are independently checked by Lean 4.36 with warningAsError, and depend only on propext, Classical.choice, Quot.sound.
