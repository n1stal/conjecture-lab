module
public import NPScalarModel
public import NPModel
public import QRepresentation
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
@[expose] public section
namespace PureMulti
open Module Submodule Set
noncomputable section
universe u v
variable {F : Type u} {K : Type v} [Field F] [Field K]

/-- The genuine non-Pappus q-rank admits no representation by a matrix over any
field extension. This strengthens the scalar ordinary obstruction to the
source's q-matroid model. -/
theorem np_no_scalar_rep (f : F →+* K) (r : ℕ) (a : Fin 9 → Fin r → K) :
    ¬(∀ U : Submodule F (Fin 9 → F),
        FulcherCoordinate.representedRank f a U = npQRank U) := by
  classical
  intro h
  have hcoord (S : Finset (Fin 9)) :
      finrank K (span K (a '' (↑S:Set (Fin 9)))) = npRank S := by
    have h' := h (coordSpace S)
    rw [npQRank_coord] at h'
    unfold coordSpace at h'
    rw [FulcherCoordinate.representedRank_coord] at h'
    exact h'
  let V := span K (Set.range a)
  have hd : finrank K V = 3 := by
    have h' := hcoord Finset.univ
    rw [Finset.coe_univ,Set.image_univ] at h'
    change finrank K V = _ at h'
    rw [show npRank (Finset.univ : Finset (Fin 9)) = 3 from by
      unfold npRank npBad npBadSets
      decide] at h'
    exact h'
  let B : Basis (Fin 3) K V := (Module.finBasis K V).reindex (finCongr hd)
  let sp : Fin 9 → V := fun i => ⟨a i,subset_span ⟨i,rfl⟩⟩
  let b : Fin 9 → Fin 3 → K := B.equivFun ∘ sp
  have hindep (S : Finset (Fin 9)) :
      LinearIndepOn K b (↑S:Set (Fin 9)) ↔ LinearIndepOn K a (↑S:Set (Fin 9)) := by
    change LinearIndependent K (fun x:↥(↑S:Set (Fin 9))=>B.equivFun (sp x.val)) ↔
      LinearIndependent K (fun x:↥(↑S:Set (Fin 9))=>a x.val)
    constructor
    · intro h'
      have hV : LinearIndependent K (fun x:↥(↑S:Set (Fin 9))=>sp x.val) :=
        LinearIndependent.of_comp B.equivFun.toLinearMap h'
      exact hV.map' V.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    · intro h'
      have hV : LinearIndependent K (fun x:↥(↑S:Set (Fin 9))=>sp x.val) :=
        LinearIndependent.of_comp V.subtype h'
      exact hV.map' B.equivFun.toLinearMap (LinearMap.ker_eq_bot.mpr B.equivFun.injective)
  apply nonpappus_no_scalar b
  intro S hS
  rw [hindep]
  have hRange : Set.range (fun x : ↥(↑S:Set (Fin 9)) => a x.val) = a '' (↑S:Set (Fin 9)) := by
    ext x; simp
  rw [LinearIndepOn,linearIndependent_iff_card_eq_finrank_span,hRange]
  rw [Set.finrank]
  have hc : Fintype.card ↥(↑S:Set (Fin 9)) = S.card := by simp
  rw [hc]
  rw [hcoord,hS]
  by_cases hb : npBad S <;> simp [npRank,hb,hS]

#print axioms np_no_scalar_rep
end
end PureMulti
