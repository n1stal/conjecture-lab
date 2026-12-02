# Schrijver–Seymour: zero-sum spanning trees and represented matroids

This result proves all three graph conjectures in Schrijver and Seymour (1990), *Spanning Trees of Different Weights*, for all group orders:

- **Conjecture 1.2:** a p-vertex-connected graph with number of vertices congruent to 1 modulo p admits a zero-weight spanning tree under any weighting by an abelian group of order p.
- **Conjecture 1.3:** if every edge subset admits a spanning tree with its intersection size divisible by p, then every weighting by an abelian group of order p has a zero-weight spanning tree.
- **Conjecture 1.4:** if a weighting modulo p avoids zero for every spanning tree, then a binary-valued weighting does so as well.

The theorem also establishes Conjecture 2.4 in the characteristic-zero representable-matroid case and Conjecture 4.2 in the exact stabilizer form for every characteristic-zero representable finite matroid and arbitrary abelian group, including infinite groups; for finite groups the result additionally holds in every representation characteristic coprime to the group order. **The unrestricted nonrepresentable-matroid conjectures 2.4 and 4.2 are not claimed.**

The solution uses actual Mathlib matroids, their bases and ranks, exact stabilizers and literal `SimpleGraph.IsTree`. A labelled endpoint graph model allows parallel edges and loops, with the original edge set retained. All graph clauses are verified in both models. The new determinant-span inequality and Fourier-dimension argument supply the rank deficit needed by Schrijver–Seymour's original Section 3 argument. Their prime-order theorem, the partition-count lemma and connectivity lemma are credited; the proof extends to every composite order.

- [PROOF.md](PROOF.md): full written proof of zero-sum and binary graph claims and cocircuit corollary.
- [DETERMINANT-PROOF.md](DETERMINANT-PROOF.md): original new determinant-rank theorem and arbitrary-abelian-group extension.
- [GRAPH-BRIDGE.md](GRAPH-BRIDGE.md): explicit rational incidence representation and vertex connectivity proof.
- [formalization.yaml](formalization.yaml): sources and exact scope; [comparator.json](comparator.json): selected theorem declarations.
- [MODULES.txt](MODULES.txt): source dependency replay order.

Research directed by Jaime Nistal, with OpenAI Codex/Dot AI-assisted mathematical discovery and formal verification. The source statement, proofs and subsequent literature were independently reviewed, with no later general resolution of graph conjectures 1.2–1.4 identified. No absolute priority is claimed.
