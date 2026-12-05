module
public import SSCyclePad

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

/-- The same two fixed graph classes have witnesses of at least
2^(floor(sqrt(n)/16384)) members for every sufficiently large ambient n.
No subsequence or unspecified growth constant is needed. -/
theorem even_cycle_union_exponential_root :
    ∃ L0 L1:Set GraphRepresentative,
      EvenCycleRepresentatives (L0∪L1) ∧
      PolynomialClass L0 ∧ PolynomialClass L1 ∧
      ¬PolynomialClass (L0∪L1) ∧
      ∀ n,cycleHost 0≤n→∃ F:Finset (Graph n),FamilyOK (OfGraphClass (L0∪L1)) F ∧
        2^(n.sqrt/16384)≤F.card := by
  refine ⟨evenCycleClass chosenCycleA chosenCycleCol false,evenCycleClass chosenCycleA chosenCycleCol true,
    ?_,chosen_cycle_poly false,chosen_cycle_poly true,even_cycle_union_not_polynomial,?_⟩
  · intro P hP
    rcases hP with h|h
    · exact evenCycleClass_representatives _ _ false P h
    · exact evenCycleClass_representatives _ _ true P h
  · intro n hn
    obtain ⟨q,hq,hcard⟩:=cycle_witness_forall_large n hn
    refine ⟨paddedCycleFamily q n hq,paddedCycleFamily_ok q n hq,?_⟩
    rwa [paddedCycleFamily_card]

end SSGraphIntersections.UnionCounterexample
#print axioms SSGraphIntersections.UnionCounterexample.even_cycle_union_exponential_root
