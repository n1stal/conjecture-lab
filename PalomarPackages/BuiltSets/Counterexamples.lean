module
public import Boolean
public import Mathlib.Data.Fintype.Perm
@[expose] public section
open Finset
namespace BuiltSets

def g3 : Finset (Finset (Fin 3)) := {{0},{1},{2},{0,1},{0,1,2}}
def h3 : Finset (Finset (Fin 3)) := {{0},{1},{2},{1,2},{0,1,2}}
def meet3 : Finset (Finset (Fin 3)) := {{0},{1},{2},{0,1,2}}

def g4 : Finset (Finset (Fin 4)) := {{0},{1},{2},{3},{0,1},{0,1,2}}
def h4 : Finset (Finset (Fin 4)) := {{0},{1},{2},{3},{2,3},{0,2,3}}
def join4 : Finset (Finset (Fin 4)) := {{0},{1},{2},{3},{0,1},{2,3},{0,1,2},{0,2,3},{0,1,2,3}}

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem g3_building : Building g3 := boolean_building (by decide) (by decide) (by unfold OverlapClosed; decide)
theorem h3_building : Building h3 := boolean_building (by decide) (by decide) (by unfold OverlapClosed; decide)
theorem meet3_building : Building meet3 := boolean_building (by decide) (by decide) (by unfold OverlapClosed; decide)
theorem meet3_eq : g3∩h3=meet3 :=by decide

def anti3 (T:Finset (Finset (Fin 3))) := ∀u∈T,∀v∈T,u≠v→¬u≤v
instance (T:Finset (Finset (Fin 3))):Decidable (anti3 T) :=by unfold anti3;infer_instance
def pair3 (G T:Finset (Finset (Fin 3))) := ∃u∈T,∃v∈T,u≠v ∧ u⊔v∈G
instance (G T:Finset (Finset (Fin 3))):Decidable (pair3 G T) :=by unfold pair3;infer_instance

theorem g3_flag:Flag g3 :=by
  unfold Flag
  intro S hS
  have h : ∀ T∈g3.powerset,anti3 T→2≤T.card→T.sup id∈g3→pair3 g3 T:=by decide
  exact h S (mem_powerset.mpr hS)
theorem h3_flag:Flag h3 :=by
  unfold Flag
  intro S hS
  have h : ∀ T∈h3.powerset,anti3 T→2≤T.card→T.sup id∈h3→pair3 h3 T:=by decide
  exact h S (mem_powerset.mpr hS)
theorem meet3_nonflag : ¬Flag meet3 :=by
  intro h
  have hbad:=h ({{0},{1},{2}} : Finset (Finset (Fin 3))) (by decide) (by decide) (by decide) (by decide)
  exact (by decide : ¬∃u∈({{0},{1},{2}} : Finset (Finset (Fin 3))),∃v∈({{0},{1},{2}} : Finset (Finset (Fin 3))),u≠v ∧ u⊔v∈meet3) hbad

theorem g3_complete : CompleteBoolean g3 :=by
  refine ⟨Equiv.refl _,?_⟩
  decide

theorem h3_complete : CompleteBoolean h3 :=by
  refine ⟨Equiv.swap 0 2,?_⟩
  decide

theorem meet3_noncomplete : ¬CompleteBoolean meet3 :=by unfold CompleteBoolean; decide

theorem g4_building : Building g4 := boolean_building (by decide) (by decide) (by unfold OverlapClosed; decide)
theorem h4_building : Building h4 := boolean_building (by decide) (by decide) (by unfold OverlapClosed; decide)
theorem join4_building : Building join4 := boolean_building (by decide) (by decide) (by unfold OverlapClosed; decide)

theorem g4_complete : CompleteBoolean g4 :=by
  refine ⟨Equiv.refl _,?_⟩
  decide

theorem h4_complete : CompleteBoolean h4 :=by
  refine ⟨Equiv.swap 0 3,?_⟩
  decide

theorem join4_noncomplete : ¬CompleteBoolean join4 :=by unfold CompleteBoolean; decide

theorem join4_isJoin : BuildingJoin g4 h4 join4 :=by
  refine ⟨join4_building,by decide,by decide,?_⟩
  intro K hK hGK hHK x hx
  have hTop:({0,1,2,3}:Finset (Fin 4))∈K :=by
    have h:=building_overlap hK {0,1,2} (hGK (by decide)) {0,2,3} (hHK (by decide)) (by decide)
    exact (show ({0,1,2}:Finset (Fin 4))⊔{0,2,3}={0,1,2,3} by decide) ▸ h
  have hIn:x∈g4∪h4 ∨ x={0,1,2,3}:=by
    have he:join4=(g4∪h4)∪{{0,1,2,3}}:=by decide
    rw [he,mem_union,mem_singleton] at hx
    exact hx
  rcases hIn with hIn|rfl
  · rcases mem_union.mp hIn with h|h
    · exact hGK h
    · exact hHK h
  · exact hTop

theorem flag_not_meet_closed : ∃ G H:Finset (Finset (Fin 3)),
    Building G ∧ Building H ∧ Flag G ∧ Flag H ∧ Building (G∩H) ∧ ¬Flag (G∩H) :=by
  exact ⟨g3,h3,g3_building,h3_building,g3_flag,h3_flag,meet3_eq ▸ meet3_building,meet3_eq ▸ meet3_nonflag⟩

theorem complete_not_meet_closed : ∃ G H:Finset (Finset (Fin 3)),
    Building G ∧ Building H ∧ CompleteBoolean G ∧ CompleteBoolean H ∧ Building (G∩H) ∧ ¬CompleteBoolean (G∩H) :=by
  exact ⟨g3,h3,g3_building,h3_building,g3_complete,h3_complete,meet3_eq ▸ meet3_building,meet3_eq ▸ meet3_noncomplete⟩

theorem complete_not_join_closed : ∃ G H J:Finset (Finset (Fin 4)),
    Building G ∧ Building H ∧ CompleteBoolean G ∧ CompleteBoolean H ∧ BuildingJoin G H J ∧ ¬CompleteBoolean J :=by
  exact ⟨g4,h4,join4,g4_building,h4_building,g4_complete,h4_complete,join4_isJoin,join4_noncomplete⟩

#print axioms flag_not_meet_closed
#print axioms complete_not_meet_closed
#print axioms complete_not_join_closed
end BuiltSets
