module

/- Exact finite sign algebra. The analytic support hypotheses are proved in
InnerWigner, and the actual convolution equality in InnerCrossInterference.
No finite approximation of phase space. -/
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

noncomputable section
open scoped BigOperators

namespace InnerInterference

def sign (i j : Fin 3) : ℂ :=
  if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then -1 else 1

def negVector (i : Fin 3) : ℂ := if i=0 then -1 else 1

theorem sign_symm (i j : Fin 3) : sign i j=sign j i := by
  fin_cases i <;> fin_cases j <;> norm_num [sign]

@[simp] theorem sign_diag (i : Fin 3) : sign i i=1 := by
  fin_cases i <;> norm_num [sign]

@[simp] theorem sign_sq (i j : Fin 3) : sign i j*sign i j=1 := by
  fin_cases i <;> fin_cases j <;> norm_num [sign]

@[simp] theorem sign_star (i j : Fin 3) : star (sign i j)=sign i j := by
  fin_cases i <;> fin_cases j <;> norm_num [sign]

@[simp] theorem negVector_star (i : Fin 3) : star (negVector i)=negVector i := by
  fin_cases i <;> norm_num [negVector]

theorem negative_eigenvector (i : Fin 3) :
    (∑ j : Fin 3, sign i j * negVector j) = -negVector i := by
  fin_cases i <;> norm_num [Fin.sum_univ_three,sign,negVector]

theorem negative_evaluation :
    (1/3:ℂ) * (∑ i : Fin 3, ∑ j : Fin 3,
      sign i j*negVector i*negVector j) = -1 := by
  norm_num [Fin.sum_univ_three,sign,negVector]

/-- The coefficient product does not change when the first indices cross,
because nonzero factors occupy the same unordered packet strip. -/
theorem crossed_sign_local (w : Fin 3 → Fin 3 → ℂ)
    (hzero : ∀ i j k l,
      ¬ ((i=k ∧ j=l) ∨ (i=l ∧ j=k)) → w i j*w k l=0)
    (i j k l : Fin 3) :
    sign i j*sign k l*(w k j*w i l) =
      sign k j*sign i l*(w k j*w i l) := by
  by_cases h : (k=i ∧ j=l) ∨ (k=l ∧ j=i)
  · rcases h with ⟨hki,hjl⟩ | ⟨hkl,hji⟩
    · rw [hki,hjl]
    · rw [hkl,hji]
      simp only [sign_diag,one_mul,sign_symm l i,sign_sq]
  · rw [hzero k j i l h,mul_zero,mul_zero]

theorem crossed_sign_sum (w : Fin 3 → Fin 3 → ℂ)
    (hzero : ∀ i j k l,
      ¬ ((i=k ∧ j=l) ∨ (i=l ∧ j=k)) → w i j*w k l=0) :
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      sign i j*sign k l*(w k j*w i l)) =
      (∑ i : Fin 3, ∑ j : Fin 3, sign i j*w i j)^2 := by
  simp_rw [crossed_sign_local w hzero]
  simp only [Fin.sum_univ_three]
  ring

/-- Companion sign ambiguity: the pointwise square equals the all-positive
pure-state square. -/
theorem same_square (w : Fin 3 → Fin 3 → ℂ)
    (hzero : ∀ i j k l,
      ¬ ((i=k ∧ j=l) ∨ (i=l ∧ j=k)) → w i j*w k l=0) :
    (∑ i : Fin 3, ∑ j : Fin 3, sign i j*w i j)^2 =
      (∑ i : Fin 3, ∑ j : Fin 3, w i j)^2 := by
  have h : ∀ i j k l : Fin 3,
      sign i j*sign k l*(w i j*w k l)=w i j*w k l := by
    intro i j k l
    by_cases he : (i=k ∧ j=l) ∨ (i=l ∧ j=k)
    · rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [sign_sq,one_mul]
      · rw [sign_symm j i,sign_sq,one_mul]
    · rw [hzero i j k l he,mul_zero]
  simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  calc
    _ = sign i j*sign k l*(w i j*w k l) := by ring
    _ = w i j*w k l := h i j k l
    _ = _ := mul_comm _ _

end InnerInterference
