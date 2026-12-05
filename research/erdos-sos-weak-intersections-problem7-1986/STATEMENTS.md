# Source and scope

[Problem 7, pp. 68–69, Erdős and T. Sós (1986)](https://www.renyi.hu/~p_erdos/1986-14.pdf#page=8) asks whether sufficiently large induced subgraphs having independence number at least ε times the square root of size forces a gap from one half in the normalized weak-intersection maximum.

[Final Lean theorem](source/ESWeakP7Final.lean): there is a positive universal integer C such that for every positive t there are a graph G on n≥t vertices and an actual edge-intersecting family F of vertex subsets with the following two properties. For EVERY vertex subset S the graph contains an independent I⊆S with |S|≤C²|I|²; and |F|/2ⁿ ≥ (1−1/t)/2. These are simultaneous properties of the same G. Relabeling is literal, rather than a weight-only surrogate. The original strict version follows with ε=1/(2C). All complements are disjoint, giving the universal upper bound 1/2. This witness refutes the proposed universal gap, but is not triangle-free.
    
The human proof and the finite Lean proof use different dyadic scaling constants and elementary concentration estimates. The shared mathematical statement is recorded above. The finite formalization uses actual rational graph probabilities; its anti-concentration does not assume a central limit theorem. No journal approval or human peer review is represented.
