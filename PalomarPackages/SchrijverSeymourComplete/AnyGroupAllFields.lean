module
public import AnyGroupTheorem
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
@[expose] public section
noncomputable section
open Set Submodule BigOperators Module
namespace DeterminantalKneser
variable {K E G : Type*} [Field K] [CharZero K] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [DecidableEq G] {r:ℕ}
set_option linter.unusedSectionVars false

/-- Schrijver–Seymour's exact stabilizer bound for all finite matroids
representable over a characteristic-zero field, and arbitrary abelian
label groups. Only nonempty label cosets contribute to activeRankSum. -/
theorem schrijver_seymour_representable_any_group
    (M:Matroid E) (v:E→Fin r→K) (w:E→G)
    (h:MatrixRepresents M v) (hV:span K (range v)=⊤) :
    let S := anyBaseSums M w
    let H := weightStab S
    Nat.card H * (1 + activeRankSum M w H - M.eRank.toNat) ≤ S.card := by
  classical
  let L := AlgebraicClosure K
  let v' : E→Fin r→L := fun e j => algebraMap K L (v e j)
  have h' : MatrixRepresents M v' := by
    refine ⟨h.1,?_⟩
    intro X
    rw [h.2 X]
    change LinearIndependent K (fun e:X => v e) ↔
      LinearIndependent L (fun e:X => algebraMap K L ∘ v e)
    exact (linearIndependent_algebraMap_comp_iff (R:=K) (S:=L)).symm
  have hV' : span L (range v')=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hr := rank_eq_span M v' h' M.E
    rw [Matroid.eRk_ground,h'.1,image_univ,matroid_rank M v h hV] at hr
    rw [finrank_fintype_fun_eq_card,Fintype.card_fin]
    exact hr.symm
  exact schrijver_seymour_any_group_algclosed M v' w h' hV'

#print axioms schrijver_seymour_representable_any_group
end DeterminantalKneser
