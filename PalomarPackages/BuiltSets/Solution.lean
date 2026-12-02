module
public import FlagIso
public import CompleteIso
public import CompleteInternal
@[expose] public section
open Finset
namespace BuiltSets

/-- Every finite lattice has an ambient building-set join of two flag
building sets, and that join is flag. -/
theorem flag_ambient_join_closed {L:Type} [Lattice L] [OrderBot L] [DecidableEq L] [Fintype L]
    (G H:Finset L) (hG:Building G) (hH:Building H) (hfG:Flag G) (hfH:Flag H) :
    ∃ J, BuildingJoin G H J ∧ Flag J :=
  flag_join_exists hG hH hfG hfH

/-- Flag building sets need not be closed under ambient meets, already
on the Boolean matroid of rank three. -/
theorem flag_ambient_meet_failure :
    ∃ G H:Finset (Finset (Fin 3)),
      Building G ∧ Building H ∧ Flag G ∧ Flag H ∧ Building (G∩H) ∧ ¬Flag (G∩H) :=
  flag_not_meet_closed

/-- Complete building sets need not be closed under ambient meets. -/
theorem complete_ambient_meet_failure :
    ∃ G H:Finset (Finset (Fin 3)),
      Building G ∧ Building H ∧ CompleteBoolean G ∧ CompleteBoolean H ∧ Building (G∩H) ∧ ¬CompleteBoolean (G∩H) :=
  complete_not_meet_closed

/-- Complete building sets need not be closed under ambient joins. -/
theorem complete_ambient_join_failure :
    ∃ G H J:Finset (Finset (Fin 4)),
      Building G ∧ Building H ∧ CompleteBoolean G ∧ CompleteBoolean H ∧ BuildingJoin G H J ∧ ¬CompleteBoolean J :=
  complete_not_join_closed

/-- The complete-building-set poset need not even have an intrinsic join
for two of its elements. -/
theorem complete_intrinsic_join_failure :
    ∃ G H:Finset (Finset (Fin 4)),
      Building G ∧ Building H ∧ CompleteBoolean G ∧ CompleteBoolean H ∧
      ¬ ∃ J:Finset (Finset (Fin 4)), Building J ∧ CompleteBoolean J ∧ G⊆J ∧ H⊆J ∧
        ∀ K:Finset (Finset (Fin 4)), Building K→CompleteBoolean K→G⊆K→H⊆K→J⊆K :=
  complete_not_internal_join

#print axioms flag_ambient_join_closed
#print axioms flag_ambient_meet_failure
#print axioms complete_ambient_meet_failure
#print axioms complete_ambient_join_failure
#print axioms complete_intrinsic_join_failure
end BuiltSets
