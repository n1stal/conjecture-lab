module
public import BuiltCounterexamples
@[expose] public section
open Finset
namespace BuiltSets

def upper1 : Finset (Finset (Fin 4)) := insert {0,2} join4
def upper2 : Finset (Finset (Fin 4)) := insert {0,1,3} (insert {0,3} join4)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem upper1_building : Building upper1 := boolean_building (by decide) (by decide) (by unfold OverlapClosed;decide)
theorem upper2_building : Building upper2 := boolean_building (by decide) (by decide) (by unfold OverlapClosed;decide)
theorem upper1_complete : CompleteBoolean upper1 :=by
  refine ⟨Equiv.swap 1 2,?_⟩
  decide
theorem upper2_complete : CompleteBoolean upper2 :=by
  refine ⟨Equiv.swap 2 3,?_⟩
  decide

theorem complete_not_internal_join : ∃ G H:Finset (Finset (Fin 4)),
    Building G ∧ Building H ∧ CompleteBoolean G ∧ CompleteBoolean H ∧
    ¬ ∃ J:Finset (Finset (Fin 4)), Building J ∧ CompleteBoolean J ∧ G⊆J ∧ H⊆J ∧
       ∀ K:Finset (Finset (Fin 4)), Building K→CompleteBoolean K→G⊆K→H⊆K→J⊆K :=by
  refine ⟨g4,h4,g4_building,h4_building,g4_complete,h4_complete,?_⟩
  rintro ⟨J,hJ,hCJ,hGJ,hHJ,hLeast⟩
  have h1:=hLeast upper1 upper1_building upper1_complete (by decide) (by decide)
  have h2:=hLeast upper2 upper2_building upper2_complete (by decide) (by decide)
  have hl:J⊆join4:=by
    have he:upper1∩upper2=join4:=by decide
    rw [←he]
    intro x hx; exact mem_inter.mpr ⟨h1 hx,h2 hx⟩
  have hr:=join4_isJoin.2.2.2 J hJ hGJ hHJ
  exact join4_noncomplete (Subset.antisymm hl hr ▸ hCJ)

#print axioms complete_not_internal_join
end BuiltSets
