module
public import DuffusSandsLattice

/-!
# Exact reverse Birkhoff bridge

For a finite poset, its lattice of all actual lower sets is a genuine
finite distributive lattice. Its join-irreducibles are precisely the
principal lower sets. These are identified with the original points,
including their upper-interval cardinalities, by the proved Mathlib
isomorphism `OrderIso.supIrredLowerSet`.
-/

@[expose] public section
noncomputable section

namespace DuffusSands
open scoped BigOperators Classical
universe v
variable {α : Type v} [Fintype α] [DecidableEq α] [PartialOrder α]
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false

/-- Regard the actual carrier of a lower set as a finite set. -/
def lowerSetFinset (D : LowerSet α) : Finset α :=
  Finset.univ.filter (fun a => a∈D)

@[simp] lemma lowerSetFinset_mem (D : LowerSet α) (a : α) :
    a∈lowerSetFinset D ↔ a∈D := by
  simp [lowerSetFinset]

lemma lowerSetFinset_injective : Function.Injective (lowerSetFinset (α:=α)) := by
  intro D E h
  ext a
  calc
    a∈D ↔ a∈lowerSetFinset D := (lowerSetFinset_mem D a).symm
    _ ↔ a∈lowerSetFinset E := by rw [h]
    _ ↔ a∈E := lowerSetFinset_mem E a

/-- Finiteness of the actual lower-set lattice, not a proxy lattice. -/
@[instance_reducible] def lowerSetFintype (α : Type v) [Fintype α] [DecidableEq α] [PartialOrder α] :
    Fintype (LowerSet α) :=
  Fintype.ofInjective lowerSetFinset lowerSetFinset_injective

lemma lowerSetFinset_lower (D : LowerSet α) : Lower (lowerSetFinset D) := by
  intro x y hy hxy
  exact (lowerSetFinset_mem D x).mpr
    (D.lower hxy ((lowerSetFinset_mem D y).mp hy))

/-- Every finite ideal is an actual lower set. -/
def idealAsLowerSet (I : Finset α) (hI : Lower I) : LowerSet α :=
  ⟨(I : Set α), fun _ _ hle hy => hI hy hle⟩

@[simp] lemma lowerSetFinset_of_ideal (I : Finset α) (hI : Lower I) :
    lowerSetFinset (idealAsLowerSet I hI)=I := by
  ext a
  rw [lowerSetFinset_mem]
  rfl

section FiniteLattice
variable [Fintype (LowerSet α)] [DecidableEq (LowerSet α)]

lemma lowerSet_iert (α : Type v) [Fintype α] [DecidableEq α] [PartialOrder α]
    [Fintype (LowerSet α)] [DecidableEq (LowerSet α)] :
    (Finset.univ : Finset (LowerSet α)).image lowerSetFinset=ideals α := by
  ext I
  constructor
  · intro h
    obtain ⟨D,_,rfl⟩ := Finset.mem_image.mp h
    exact mem_ideals.mpr (lowerSetFinset_lower D)
  · intro h
    have hl := mem_ideals.mp h
    exact Finset.mem_image.mpr
      ⟨idealAsLowerSet I hl,Finset.mem_univ _,lowerSetFinset_of_ideal I hl⟩

lemma lowerSet_card : Fintype.card (LowerSet α)=(ideals α).card := by
  rw [← lowerSet_iert α,Finset.card_image_of_injective _ lowerSetFinset_injective,
    Finset.card_univ]

/-- The exact identification of the original points with the
join-irreducible elements of the actual lower-set lattice. -/
def lowerSetIrredIso : α ≃o JoinIrreds (LowerSet α) :=
  OrderIso.supIrredLowerSet

lemma lowerSet_irred_card : Fintype.card (JoinIrreds (LowerSet α))=Fintype.card α :=
  (Fintype.card_congr (lowerSetIrredIso (α:=α)).toEquiv).symm

@[simp] lemma lowerSetIrred_le (a : α) (D : LowerSet α) :
    ((lowerSetIrredIso a : JoinIrreds (LowerSet α)) : LowerSet α)≤D ↔ a∈D := by
  unfold lowerSetIrredIso
  rw [OrderIso.supIrredLowerSet_apply]
  exact LowerSet.Iic_le

/-- Original-point frequency is literally the cardinality of the
principal upper interval of its join-irreducible lower set. -/
lemma lowerSet_frequency (a : α) :
    latticeUpperCount (LowerSet α) (lowerSetIrredIso a)=u a := by
  have he : (Finset.univ.filter (fun D : LowerSet α =>
      ((lowerSetIrredIso a : JoinIrreds (LowerSet α)) : LowerSet α)≤D)).image
      lowerSetFinset=containing a := by
    ext I
    constructor
    · intro h
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp h
      exact mem_containing.mpr ⟨lowerSetFinset_lower D,
        (lowerSetFinset_mem D a).mpr
          ((lowerSetIrred_le a D).mp (Finset.mem_filter.mp hD).2)⟩
    · intro h
      obtain ⟨hl,ha⟩ := mem_containing.mp h
      let D := idealAsLowerSet I hl
      have hmem : a∈D := ha
      refine Finset.mem_image.mpr ⟨D,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(lowerSetIrred_le a D).mpr hmem⟩,?_⟩
      exact lowerSetFinset_of_ideal I hl
  unfold latticeUpperCount u
  rw [←he,Finset.card_image_of_injective _ lowerSetFinset_injective]

lemma lowerSet_power_sum (c : ℝ) :
    (∑ j : JoinIrreds (LowerSet α), c^(latticeUpperCount (LowerSet α) j)) =
      ∑ a : α,c^(u a) := by
  symm
  apply Fintype.sum_equiv (lowerSetIrredIso (α:=α)).toEquiv
  intro a
  rw [show (lowerSetIrredIso (α:=α)).toEquiv a=lowerSetIrredIso a by rfl,
    lowerSet_frequency]

/-- The literal lattice inequality is equivalent to the original
finite-poset inequality on this actual lower-set lattice. -/
lemma lowerSet_literal_iff (c : ℝ) :
    ((Fintype.card (JoinIrreds (LowerSet α)):ℝ)*
        c^((Fintype.card (LowerSet α):ℝ)/2) ≤
          ∑ j : JoinIrreds (LowerSet α),c^(latticeUpperCount (LowerSet α) j))
      ↔ ((Fintype.card α:ℝ)*c^(((ideals α).card:ℝ)/2) ≤
          ∑ a : α,c^(u a)) := by
  rw [lowerSet_irred_card,lowerSet_card,lowerSet_power_sum]

end FiniteLattice

#print axioms lowerSet_card
#print axioms lowerSet_frequency
#print axioms lowerSet_literal_iff
end DuffusSands
end
