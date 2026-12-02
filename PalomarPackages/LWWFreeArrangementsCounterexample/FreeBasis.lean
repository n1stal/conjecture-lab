module
public import FreeModel
@[expose] public section
namespace LWWFree
open MvPolynomial Finset Submodule Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K:Type*} [Field K] [CharZero K]

@[simp] theorem zv_one (z:Vectors K):zv z 1=z 0 := rfl
@[simp] theorem zv_two (z:Vectors K):zv z 2=z 1 := rfl
@[simp] theorem zv_three (z:Vectors K):zv z 3=z 2 := rfl
@[simp] theorem zv_four (z:Vectors K):zv z 4=z 3 := rfl

theorem basis_log (chain:Bool)(i:Fin 4):logarithmic chain (basisVec (K:=K) chain i) := by
  intro e
  cases chain <;> fin_cases i <;> fin_cases e <;> simp [basisVec,factor,edges,delta]
  · exact ⟨Xv 2,by ring⟩
  · exact ⟨Xv 2,by ring⟩
  · exact ⟨Xv 2,by ring⟩
  · exact ⟨Xv 3-Xv 1,by ring⟩
theorem basis_upper_zero (chain:Bool)(i j:Fin 4)(h:j < i):basisVec (K:=K) chain i j=0 := by
  cases chain <;> fin_cases i <;> fin_cases j <;> simp_all [basisVec]

theorem diag_formula (chain:Bool)(i:Fin 4) :
    basisVec (K:=K) chain i i = if i=0 then factor chain 0 else
      factor chain (⟨2*i.val-1,by omega⟩:Fin 7)*factor chain (⟨2*i.val,by omega⟩:Fin 7) := by
  cases chain <;> fin_cases i <;> simp [basisVec,factor,edges,delta]

theorem diag_nonzero (chain:Bool)(i:Fin 4):basisVec (K:=K) chain i i≠0 := by
  rw [diag_formula]
  split
  · exact (factor_prime chain 0).ne_zero
  · exact mul_ne_zero (factor_prime _ _).ne_zero (factor_prime _ _).ne_zero

theorem prev_zero (z:Vectors K)(i:Fin 4)(h:∀j < i,z j=0)(j:Fin 5)(hj:j.val ≤ i.val):zv z j=0 := by
  induction j using Fin.cases with
  | zero => simp
  | succ b =>
    simp only [Fin.val_succ] at hj
    exact h b (by omega)

theorem log_dvd_diag (chain:Bool)(z:Vectors K)(hz:logarithmic chain z)(i:Fin 4)(h:∀j < i,z j=0) :
    basisVec chain i i ∣ z i := by
  rw [diag_formula]
  split
  · subst i
    cases chain <;> simpa [edges,factor] using hz 0
  · rename_i hi
    let a : Fin 7 := ⟨2*i.val-1,by omega⟩
    let b : Fin 7 := ⟨2*i.val,by omega⟩
    have hab:a≠b := by intro he; have hh:=congrArg Fin.val he; dsimp [a,b] at hh; omega
    have h1 : (edges chain a).1=i.succ ∧ (edges chain a).2.val ≤ i.val := by
      cases chain <;> fin_cases i <;> simp_all [a,edges]
    have h2 : (edges chain b).1=i.succ ∧ (edges chain b).2.val ≤ i.val := by
      cases chain <;> fin_cases i <;> simp_all [b,edges]
    have ha:factor chain a ∣ z i := by
      have hh := hz a
      rw [h1.1,zv_succ,prev_zero z i h _ h1.2,sub_zero] at hh
      exact hh
    have hb:factor chain b ∣ z i := by
      have hh := hz b
      rw [h2.1,zv_succ,prev_zero z i h _ h2.2,sub_zero] at hh
      exact hh
    exact pair_product_dvd (factor_prime chain a) (factor_not_dvd chain a b hab) ha hb

end
end LWWFree
