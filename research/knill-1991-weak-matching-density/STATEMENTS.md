# Exact native definitions and original questions

Emanuel Knill, [*Generalized degrees and densities for families of sets*](https://arxiv.org/pdf/math/9411220), Ph.D. thesis (University of Colorado, Boulder, 1991; arXiv 1994). The weak downward matching question is explicitly posed in Section 4.2, printed p.54 (PDF page 58); P-density is asked in Section 4.8, printed p.73 (PDF page 77). The earlier definitions and stronger negative examples are distinguished in the manuscript.

The native [KnillModel.lean](source/KnillModel.lean) defines actual order-preserving maps between finite partially ordered types, upper filters, and JoinIrred a := ∀ b c, b ⊔ c = a → b = a ∨ c = a (Knill's inclusive bottom convention). TypedMaps P L a F is the subtype of maps f satisfying Monotone f and ∀ x, a ≤ f x ↔ x ∈ F. WeakDownward P L requires one join-irreducible a for which the actual cardinality of the full type is at most that of every filtered type.

- [KnillWeak.knill_weak_downward_question_false](source/KnillDisproof.lean): negates the exact universal statement for nontrivial finite lattices and finite posets. rank_three_weak_downward_false supplies all n≥4 on a fixed 17-element star; four_element_poset_failure supplies a 4-element star for n≥64.
- [KnillDensity.DensityProperty](source/KnillDensityDisproof.lean): literal integer cross-multiplication of the principal-upper-filter P-density bound, card(Filters P) * card(TypedMaps P L a univ) ≤ card(AllMaps P L) for one join-irreducible.
- [KnillDensity.density_separation](source/KnillDensityDisproof.lean): on the actual cycle-six closure lattice, all-map cardinality ≤29^(r+1) and filter count times every eligible full-type count ≥32^r.
- [KnillDensity.fixed_lattice_density_false](source/KnillDensityDisproof.lean): one actual fixed 29-element lattice refutes the density property for every complete two-layer poset with r≥50 per layer.
- [KnillDensity.knill_density_question_false](source/KnillDensityDisproof.lean): negates the universal finite-lattice P-density property; actual lattices are semilattices, so this refutes the stated broader universal question.

Seven original source hashes and both sets of raw logs were checked against the archived strict fresh manifest. All 21 printed axiom lists are standard3. The paper contains the verified theorem ranges and proofs only. No conclusion on the one-point source-poset case (ordinary Frankl) is claimed.
