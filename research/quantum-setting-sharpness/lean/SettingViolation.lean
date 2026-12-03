module
public import SettingQubit
@[expose] public section
namespace SettingSharp
open scoped BigOperators Pointwise
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {I J A : Type}[Fintype I][Fintype J][Fintype A]

theorem DoubleTie.col_zero {F : BellForm I J A} (D : DoubleTie F) :
    (∑ x,interaction F D.s D.t x D.y)=0 := by
  have hs:=D.sTie
  have ht:=D.tTie
  simp only [AddForm.eval] at hs ht
  simp[interaction,D.sBit,D.tBit,Finset.sum_sub_distrib]
  linarith

theorem DoubleTie.nonzero {F : BellForm I J A} (D : DoubleTie F) :
    interaction F D.s D.t D.x D.y≠0 := by
  simpa [interaction,D.sBit,D.tBit,sub_ne_zero] using D.different

theorem mismatch_axes (r : ℝ) :
    mismatch 0 0=0 ∧ mismatch 0 1=1/2 ∧
    mismatch r 0=r^2/(1+r^2) ∧
    mismatch r 1=1/2-r/(1+r^2) := by
  refine ⟨by norm_num[mismatch],by norm_num[mismatch],by simp[mismatch],?_⟩
  unfold mismatch
  field_simp
  ring

/-- Exact two-qubit double-tie violation. Measurement settings use only
slopes 0, 1, and one explicit nonzero real slope. -/
theorem doubleTie_violation (F : BellForm I J A) (D : DoubleTie F) (x0:I) (y0:J) :
    ∃ r:I→ℝ,∃ q:J→ℝ,rawScore F x0 y0 (qubitBeh D.s D.t r q)<0 := by
  classical
  let V := interaction F D.s D.t
  let K := V D.x D.y
  let E := ∑ y∈Finset.univ.erase D.y, V D.x y
  let z := K/(|E|+1)
  let r : I→ℝ := fun x=>if x=D.x then z else 0
  let q : J→ℝ := fun y=>if y=D.y then 1 else 0
  have kz : K≠0 := D.nonzero
  have ez : 0 < |E| + 1 := by positivity
  have z2 : 0<1+z^2 := by positivity
  refine ⟨r,q,?_⟩
  have md (x:I) (y:J) : mismatch (r x) (q y)=
      (if y=D.y then 1/2 else 0) +
      (if x=D.x then if y=D.y then -z/(1+z^2) else z^2/(1+z^2) else 0) := by
    by_cases hx:x=D.x <;>by_cases hy:y=D.y <;>
      simp[r,q,hx,hy,(mismatch_axes z).1,(mismatch_axes z).2.1,
        (mismatch_axes z).2.2.1,(mismatch_axes z).2.2.2] <;>ring
  have c : (∑ x:I,∑ y:J,V x y*(if y=D.y then 1/2 else 0))=0 := by
    simp_rw[mul_ite,mul_zero,Finset.sum_ite_eq']
    simp only[Finset.mem_univ,ite_true]
    rw[←Finset.sum_mul,show (∑x:I,V x D.y)=0 from D.col_zero,zero_mul]
  have t : (∑ x:I,∑ y:J,V x y*(if x=D.x then
      if y=D.y then -z/(1+z^2) else z^2/(1+z^2) else 0)) =
      -K*z/(1+z^2)+E*z^2/(1+z^2) := by
    rw[Finset.sum_eq_single D.x]
    · simp only [ite_eq_left rfl,ite_true]
      rw[←Finset.sum_erase_add Finset.univ _ (Finset.mem_univ D.y)]
      have h : (∑ y∈Finset.univ.erase D.y,V D.x y*
          (if y=D.y then -z/(1+z^2) else z^2/(1+z^2))) =
          E*(z^2/(1+z^2)) := by
        unfold E
        rw[Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y hy
        simp[(Finset.mem_erase.mp hy).1]
      rw[h]
      simp[K]
      ring
    · intro x _ ne
      simp[ne]
    · simp
  rw[qubit_score,D.sTight,D.tTight]
  change (0:ℝ)/2+0/2+(∑x:I,∑y:J,V x y*mismatch (r x) (q y))/2<0
  simp_rw[md,mul_add,Finset.sum_add_distrib]
  rw[c,t]
  have neg : E*z^2-K*z<0 := by
    have eq : E*z^2-K*z=K^2*(E-|E|-1)/(|E|+1)^2 := by
      unfold z
      field_simp
      ring
    rw[eq]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos ez)
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero kz) (by linarith[le_abs_self E])
  have ne : 1+z^2≠0:=ne_of_gt z2
  have hg : -K*z/(1+z^2)+E*z^2/(1+z^2)=(E*z^2-K*z)/(1+z^2) := by ring
  rw[hg]
  simp only[zero_div,zero_add]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos neg z2) (by norm_num)
end
end SettingSharp
