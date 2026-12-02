module
public import FulcherLower
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Matroid Finset
open FulcherCoordinate
set_option linter.unusedSectionVars false
variable {E:Type*} [Fintype E] [DecidableEq E]

theorem nested_basis (M:Matroid E)(hM:M.E=Set.univ)
    (S:ℕ→Set E)(hS:Antitone S)(m:ℕ):
    ∃ I:Set E,M.IsBasis I (S 0) ∧ ∀ j<m,M.IsBasis (I∩S j) (S j) := by
  induction m generalizing S with
  | zero =>
    obtain ⟨I,hI⟩:=M.exists_isBasis (S 0) (by rw [hM];exact subset_univ _)
    exact ⟨I,hI,by simp⟩
  | succ m ih =>
    obtain ⟨J,hJ,hJs⟩:=ih (fun j=>S (j+1)) (fun i j h=>hS (by omega))
    obtain ⟨I,hI,hEq⟩:=hJ.exists_isBasis_inter_eq_of_superset
      (hS (by decide : 0≤0+1)) (by rw [hM];exact subset_univ _)
    refine ⟨I,hI,?_⟩
    intro j hj
    cases j with
    | zero =>
      rw [inter_eq_left.mpr hI.subset]
      exact hI
    | succ j =>
      have hjm:j<m:=by omega
      have hs:S (j+1)⊆S 1:=hS (by omega)
      have he:I∩S (j+1)=(I∩S 1)∩S (j+1):=by
        rw [inter_assoc,inter_eq_right.mpr hs]
      rw [he,hEq]
      exact hJs j hjm

theorem basis_ncard_rank (M:Matroid E){I S:Set E}(h:M.IsBasis I S):
    I.ncard=nrank M S := by rw [nrank,Set.ncard_def,h.encard_eq_eRk]

end
end CoordinateMulti
