module
public import RecskiRankFormula
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section
namespace RecskiRank
open Set Finset Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K J I : Type*} [Field K] [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]

/-- A finite family of row vectors is independent exactly when it has a nonsingular square coordinate minor. -/
theorem independent_iff_square_minor (v:J→I→K) :
    LinearIndependent K v ↔ ∃ f:J→I,Function.Injective f ∧
      (Matrix.of (fun j k=>v j (f k))).det≠0 := by
  classical
  constructor
  · intro hi
    let A : Matrix J I K:=v
    have hrow:A.rank=Fintype.card J:=LinearIndependent.rank_matrix (M:=A) hi
    have hc:finrank K (span K (range A.col))=Fintype.card J:=A.rank_eq_finrank_span_cols.symm.trans hrow
    obtain ⟨B,hB,hBc⟩:=rank_basis (K:=K) A.col
    have hcard:Fintype.card ↥(B:Set I)=Fintype.card J:=by
      have H:Fintype.card ↥(B:Set I)=B.card:=by simp
      rw [H,hBc,vrank,Set.image_univ,hc]
    let e:J≃↥(B:Set I):=Fintype.equivOfCardEq hcard.symm
    let f:J→I:=Subtype.val∘e
    have hfi:Function.Injective f:=Subtype.val_injective.comp e.injective
    let D:Matrix J J K:=fun j k=>v j (f k)
    have hd:LinearIndependent K D.col:=(linearIndependent_equiv e).mpr hB
    have hu:IsUnit D:=Matrix.linearIndependent_col_iff_isUnit.mp hd
    have hdet:IsUnit D.det:=(Matrix.isUnit_iff_isUnit_det _).mp hu
    exact ⟨f,hfi,hdet.ne_zero⟩
  · rintro ⟨f,hf,hdet⟩
    let D:Matrix J J K:=fun j k=>v j (f k)
    have hi:LinearIndependent K D.row:=Matrix.linearIndependent_rows_of_det_ne_zero hdet
    let p:(I→K)→ₗ[K](J→K):=LinearMap.funLeft K K f
    have hp:p∘v=D.row:=rfl
    rw [←hp] at hi
    exact hi.of_comp

#print axioms independent_iff_square_minor
end
end RecskiRank
