module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.LinearAlgebra.Determinant
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {K E G : Type*} [Field K] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [Fintype G] [DecidableEq G] {r:ℕ}
set_option linter.unusedSectionVars false

/-- The usual vector representation of an actual finite matroid:
    the independent sets are exactly the linearly independent indexed vectors. -/
def MatrixRepresents (M : Matroid E) (v : E→Fin r→K) : Prop :=
  M.E=Set.univ ∧ ∀ X:Set E, M.Indep X ↔ LinearIndepOn K v X

/-- Rank of every subset agrees with the dimension of its represented span. -/
theorem rank_eq_span (M : Matroid E) (v : E→Fin r→K) (h : MatrixRepresents M v)
    (X : Set E) : (M.eRk X).toNat = finrank K (span K (v '' X)) := by
  classical
  obtain ⟨B,hB⟩ := M.exists_isBasis' X
  have hi := (h.2 B).mp hB.indep
  have hspan : span K (v '' B) = span K (v '' X) := by
    apply le_antisymm (span_mono (image_mono hB.subset))
    apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    by_contra hdep
    have hne : e∉B := fun hmem => hdep (subset_span ⟨e,hmem,rfl⟩)
    have hins := hi.insert hdep
    exact hB.insert_not_indep ⟨he,hne⟩ ((h.2 (insert e B)).mpr hins)
  let : Fintype B := Fintype.ofFinite B
  have hli : LinearIndependent K (fun e:B=>v e) := hi.linearIndependent_restrict
  have hdim := linearIndependent_iff_card_eq_finrank_span.mp hli
  have hb : Set.range (fun e:B => v e) = v '' B := by aesop
  rw [Set.finrank,hb,hspan] at hdim
  have hr := hB.encard_eq_eRk
  rw [Set.encard_eq_coe_toFinset_card,Set.toFinset_card] at hr
  have hh := congrArg ENat.toNat hr
  simp only [ENat.toNat_natCast] at hh
  exact hh.symm.trans hdim

theorem matroid_rank (M : Matroid E) (v : E→Fin r→K) (h : MatrixRepresents M v)
    (hV : span K (range v)=⊤) : M.eRank.toNat = r := by
  have H := rank_eq_span M v h M.E
  rw [Matroid.eRk_ground,h.1,image_univ,hV,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at H
  exact H

end DeterminantalKneser
