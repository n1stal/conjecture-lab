module
public import NLFTCircle
public import NLFTL2Finite
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- Actual roots of unity. We prove all required orthogonality directly from
the complex exponential identity, without any numerical quadrature. -/
def root (N:ℕ):ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/(N:ℂ))

lemma root_norm (N:ℕ):‖root N‖=1 := by
  unfold root
  rw [show (2:ℂ)*(Real.pi:ℂ)*Complex.I/(N:ℂ)=
      Complex.I*((2*Real.pi/(N:ℝ):ℝ):ℂ) by push_cast;ring]
  exact Complex.norm_exp_I_mul_ofReal _

lemma root_ne_zero (N:ℕ):root N≠0:=norm_one_ne_zero (root_norm N)
lemma sample_norm (N j:ℕ):‖root N^j‖=1:=by rw [norm_pow,root_norm,one_pow]

lemma root_pow (N:ℕ)(hN:N≠0):root N^N=1 := by
  have hc:(N:ℂ)≠0:=by exact_mod_cast hN
  unfold root
  rw [←Complex.exp_nat_mul]
  rw [show (N:ℂ)*(2*(Real.pi:ℂ)*Complex.I/(N:ℂ))=2*(Real.pi:ℂ)*Complex.I by field_simp]
  exact Complex.exp_two_pi_mul_I

lemma root_zpow_iff (N:ℕ)(hN:N≠0)(e:ℤ):
    root N^e=1 ↔ (N:ℤ)∣e := by
  have hc:(N:ℂ)≠0:=by exact_mod_cast hN
  constructor
  · intro h
    unfold root at h
    rw [←Complex.exp_int_mul] at h
    obtain ⟨j,hj⟩:=Complex.exp_eq_one_iff.mp h
    let C:ℂ:=2*(Real.pi:ℂ)*Complex.I
    have hC:C≠0:=by dsimp [C];exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have he:(e:ℂ)*C=(j:ℂ)*(N:ℂ)*C := by
      change (e:ℂ)*(C/(N:ℂ))=(j:ℂ)*C at hj
      calc
        _ = ((e:ℂ)*(C/(N:ℂ)))*(N:ℂ):=by field_simp
        _ = _:=by rw [hj];ring
    have hcast:(e:ℂ)=(j:ℂ)*(N:ℂ):=mul_right_cancel₀ hC he
    have hi:e=j*(N:ℤ):=by exact_mod_cast hcast
    exact ⟨j,by rw [hi,mul_comm]⟩
  · rintro ⟨j,rfl⟩
    rw [zpow_mul,zpow_natCast,root_pow N hN,one_zpow]

theorem root_sum (N:ℕ)(hN:N≠0)(e:ℤ):
    (∑ j ∈ Finset.range N,(root N^j)^e)=if (N:ℤ)∣e then (N:ℂ) else 0 := by
  have he (j:ℕ):(root N^j)^e=(root N^e)^j := by
    rw [←zpow_natCast, zpow_comm,zpow_natCast]
  simp_rw [he]
  by_cases hd:(N:ℤ)∣e
  · rw [ite_eq_left hd,(root_zpow_iff N hN e).mpr hd]
    simp
  · rw [ite_eq_right hd,geom_sum_eq (fun hp=>hd ((root_zpow_iff N hN e).mp hp))]
    have hh:(root N^e)^N=1 := by
      rw [←he,root_pow N hN,one_zpow]
    rw [hh,sub_self,zero_div]

lemma no_dvd_small (N:ℕ)(e:ℤ)(hne:e≠0)(h:e.natAbs<N):
    ¬(N:ℤ)∣e := by
  intro H
  have hd:=Int.natCast_dvd.mp H
  have hp:0<e.natAbs:=by omega
  exact (not_le_of_gt h) (Nat.le_of_dvd hp hd)

/-- Exact coefficient extraction at a grid that separates the requested
frequency from all other present frequencies. -/
theorem grid_extract (p:Laurent)(N:ℕ)(hN:N≠0)(k:ℤ)
    (hsep:∀ i∈supp p,(i-k).natAbs<N):
    (∑ j ∈ Finset.range N,evalL p (root N^j) (norm_one_ne_zero (sample_norm N j))*
      (root N^j)^(-k))=(N:ℂ)*coef p k := by
  calc
    _ = ∑ i ∈ supp p,coef p i*(∑ j ∈ Finset.range N,(root N^j)^(i-k)) := by
      simp_rw [eval_expand,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_assoc,←zpow_add₀ (norm_one_ne_zero (sample_norm N j))]
      congr 2
    _ = _ := by
      simp_rw [root_sum N hN]
      classical
      rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro i hi hik
        rw [ite_eq_right (no_dvd_small N _ (by omega) (hsep i hi)),mul_zero]
      · intro hk
        rw [coef_eq_zero_of_notMem hk,zero_mul]

/-- Every coefficient is bounded by the actual circle sup norm. -/
theorem coef_le_circle (p:Laurent)(B:ℝ)
    (h:∀ z:ℂ,∀ hz:‖z‖=1,‖evalL p z (norm_one_ne_zero hz)‖≤B)(k:ℤ):
    ‖coef p k‖≤B := by
  let N:ℕ := (supp p).sup (fun i=>(i-k).natAbs)+1
  have hN:0<N:=by dsimp [N];omega
  have hsep:∀ i∈supp p,(i-k).natAbs<N:=by
    intro i hi
    exact Nat.lt_succ_of_le (Finset.le_sup (f:=fun i=>(i-k).natAbs) hi)
  have he:=grid_extract p N (ne_of_gt hN) k hsep
  have hs:(N:ℝ)*‖coef p k‖≤(N:ℝ)*B := calc
    _ = ‖(N:ℂ)*coef p k‖:=by rw [norm_mul,Complex.norm_natCast]
    _ = _:=congrArg norm he.symm
    _ ≤ ∑ j ∈ Finset.range N,‖evalL p (root N^j) (norm_one_ne_zero (sample_norm N j))*
      (root N^j)^(-k)‖:=norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range N,B:=by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul,norm_zpow,sample_norm,one_zpow,mul_one]
      exact h _ (sample_norm N j)
    _ = _:=by simp [nsmul_eq_mul]
  exact le_of_mul_le_mul_left hs (by exact_mod_cast hN)

theorem l2Sq_le_circle (p:Laurent)(B:ℝ)(hB:0≤B)
    (h:∀ z:ℂ,∀ hz:‖z‖=1,‖evalL p z (norm_one_ne_zero hz)‖≤B):
    l2Sq p≤B^2 := by
  have he:=coef_le_circle (p*reflect p) (B^2) (by
    intro z hz
    rw [eval_mul,eval_reflect _ z hz,norm_mul,norm_star]
    nlinarith [h z hz,norm_nonneg (evalL p z (norm_one_ne_zero hz))]) 0
  rw [coef_norm_square,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (l2Sq_nonneg p)] at he
  exact he

theorem Wnorm_sq_le_card_l2 (p:Laurent):
    Wnorm p^2≤((supp p).card:ℝ)*l2Sq p := by
  unfold Wnorm l2Sq
  simpa only [one_mul,Finset.sum_const,one_pow,nsmul_eq_mul,mul_one] using
    (Finset.sum_mul_sq_le_sq_mul_sq (supp p) (fun _=> (1:ℝ)) (fun i=>‖coef p i‖))

#print axioms grid_extract
#print axioms coef_le_circle
#print axioms l2Sq_le_circle
#print axioms Wnorm_sq_le_card_l2
end BaxterNLFT
end
