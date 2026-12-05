module
public import SSCyclePackingShape
public import SSCycleEdges

@[expose] public section
namespace SSGraphIntersections
namespace UnionCounterexample
open Finset
open scoped Classical

/-- The edge size is recovered from actual connected cycle atoms, with
the exact optional bits and all prescribed lengths. -/
theorem cycleShape_edge_card {s n:ℕ} {ell:Fin s→ℕ} {T:Finset (Fin s)}
    {G:Graph n} (hi:Function.Injective ell) (h:CycleShape ell T G) :
    G.card=∑ j:Fin s,(if j∈T then 2 else 1)*ell j := by
  classical
  let Q := (univ:Finset (Fin s)).biUnion (fun j=>cycleAtomsAt G (ell j))
  have he : Q=cycleAtoms G := by
    ext C
    constructor
    · intro hc
      obtain ⟨j,_,hj⟩:=mem_biUnion.mp hc
      exact (mem_filter.mp hj).1
    · intro hc
      obtain ⟨j,hj⟩:=h.2.2.2.2 C hc
      exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hc,hj⟩⟩
  have hd : (↑(univ:Finset (Fin s)):Set (Fin s)).PairwiseDisjoint
      (fun j=>cycleAtomsAt G (ell j)) := by
    intro i hi' j hj' hn
    apply disjoint_left.mpr
    intro C hC hC'
    exact hn (hi ((mem_cycleAtomsAt.mp hC).2.2.symm.trans (mem_cycleAtomsAt.mp hC').2.2))
  rw [cycleCovered_edge_card h.2.1 h.2.2.1,←he]
  change (∑ C∈(univ:Finset (Fin s)).biUnion (fun j=>cycleAtomsAt G (ell j)),(osupp C).card)=_
  rw [Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    _ = (cycleAtomsAt G (ell j)).card*ell j :=
      Finset.sum_const_nat (fun C hC=>(mem_cycleAtomsAt.mp hC).2.2)
    _ = _ := by rw [h.2.2.2.1 j]

end UnionCounterexample
end SSGraphIntersections
#print axioms SSGraphIntersections.UnionCounterexample.cycleShape_edge_card
