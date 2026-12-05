module
public import CentroidScalarEquality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Rev

@[expose] public section
noncomputable section

namespace Erdos1976Centroid
open Polynomial Finset
open scoped BigOperators Classical

/-- The explicit Chebyshev angles, before multiplying by the sharp radius. -/
def sharpAngle {n : ℕ} (i : Fin n) : ℝ :=
  (2*(i.val:ℝ)+1)*Real.pi/(2*(n:ℝ))

theorem sharpAngle_mem {n : ℕ} (i : Fin n) :
    sharpAngle i ∈ Set.Icc 0 Real.pi := by
  have hn : (0:ℝ)<n := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi : (i.val:ℝ)<n := by exact_mod_cast i.isLt
  constructor
  · unfold sharpAngle
    positivity
  · unfold sharpAngle
    apply (div_le_iff₀ (by positivity : 0<2*(n:ℝ))).2
    have hnum : 2*(i.val:ℝ)+1 ≤ 2*(n:ℝ) := by
      have hh : (i.val:ℝ)+1≤n := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hnum) Real.pi_pos.le]

theorem sharpAngle_rev {n : ℕ} (i : Fin n) :
    sharpAngle i.rev = Real.pi-sharpAngle i := by
  have hn : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have hid : i.rev.val+i.val+1=n := by
    rw [Fin.val_rev]
    omega
  have hiR : (i.rev.val:ℝ)+(i.val:ℝ)+1=n := by exact_mod_cast hid
  have hre : (i.rev.val:ℝ)=(n:ℝ)-(i.val:ℝ)-1 := by linarith
  unfold sharpAngle
  rw [hre]
  field_simp [hn] <;> ring

theorem sharpAngle_injective {n : ℕ} : Function.Injective (sharpAngle : Fin n→ℝ) := by
  intro i j h
  have hn : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have hle : (2*(n:ℝ))≠0 := mul_ne_zero (by norm_num) hn
  have hmul : (2*(i.val:ℝ)+1)*Real.pi = (2*(j.val:ℝ)+1)*Real.pi := by
    exact (div_left_inj₀ hle).mp h
  have hvals : (i.val:ℝ)=(j.val:ℝ) := by
    have hg := mul_right_cancel₀ Real.pi_ne_zero hmul
    linarith
  exact Fin.ext (by exact_mod_cast hvals)

/-- Explicit scaled cosine roots attain the exact sharp scalar bound in every
positive degree, with actual mean zero and all distances tested on the interval. -/
theorem centered_interval_sharp_witness {n : ℕ} (hn : 0<n) :
    ∃ b>0, ∃ x:Fin n→ℝ, Feasible n x (-b) b ∧
      b^n=(2:ℝ)^(n-1) ∧
      (rootPoly x).comp (C b*X)=Polynomial.Chebyshev.T ℝ (n:ℤ) := by
  let b : ℝ := ((2:ℝ)^(n-1)) ^ (n:ℝ)⁻¹
  have hb : 0<b := Real.rpow_pos_of_pos (by positivity) _
  have hbpow : b^n=(2:ℝ)^(n-1) :=
    Real.rpow_inv_natCast_pow (by positivity) (Nat.ne_of_gt hn)
  let x : Fin n→ℝ := fun i=>b*Real.cos (sharpAngle i)
  have hx (i:Fin n) : x i∈Set.Icc (-b) b := by
    change -b≤b*Real.cos (sharpAngle i) ∧ b*Real.cos (sharpAngle i)≤b
    constructor
    · simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (sharpAngle i)) hb.le
    · simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (sharpAngle i)) hb.le
  have hxinj : Function.Injective x := by
    intro i j h
    change b*Real.cos (sharpAngle i)=b*Real.cos (sharpAngle j) at h
    exact sharpAngle_injective
      (Real.injOn_cos (sharpAngle_mem i) (sharpAngle_mem j) (mul_left_cancel₀ hb.ne' h))
  have hxrev (i : Fin n) : x i.rev=-x i := by
    simp only [x,sharpAngle_rev,Real.cos_pi_sub,mul_neg]
  have hs0 : ∑ i,x i=0 := by
    have hr : ∑ i,x (Fin.revPerm i)=∑ i,x i := Equiv.sum_comp Fin.revPerm x
    simp only [Fin.revPerm_apply,hxrev,Finset.sum_neg_distrib] at hr
    linarith
  let T := Polynomial.Chebyshev.T ℝ (n:ℤ)
  let P := T.comp (C b⁻¹*X)
  have hTD : T.natDegree=n := by simp [T]
  have hLinD : (C b⁻¹*X : ℝ[X]).natDegree=1 :=
    natDegree_C_mul_X _ (inv_ne_zero hb.ne')
  have hPD : P.natDegree=n := by
    change (T.comp (C b⁻¹*X)).natDegree=n
    rw [natDegree_comp,hTD,hLinD,mul_one]
  have hPb : P.Monic := by
    unfold P Polynomial.Monic
    rw [leadingCoeff_comp (show (C b⁻¹*X : ℝ[X]).natDegree≠0 by rw [hLinD]; decide),
      leadingCoeff_C_mul_X,hTD]
    have hlead : T.leadingCoeff=(2:ℝ)^(n-1) := by simp [T]
    rw [hlead,inv_pow,←hbpow,mul_inv_cancel₀ (pow_ne_zero _ hb.ne')]
  have hroot (i : Fin n) : P.eval (x i)=0 := by
    have hh : (C b⁻¹*X : ℝ[X]).eval (x i)=Real.cos (sharpAngle i) := by
      simp only [eval_mul,eval_C,eval_X,x,←mul_assoc,inv_mul_cancel₀ hb.ne',one_mul]
    change (T.comp (C b⁻¹*X)).eval (x i)=0
    rw [eval_comp,hh]
    change (Polynomial.Chebyshev.T ℝ (n:ℤ)).eval (Real.cos (sharpAngle i))=0
    rw [Polynomial.Chebyshev.T_real_cos,Real.cos_eq_zero_iff]
    refine ⟨(i.val:ℤ),?_⟩
    have hnR : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
    unfold sharpAngle
    push_cast
    field_simp [hnR] <;> ring
  have hP : rootPoly x=P := (monic_eq_rootPoly_of_distinct hn P hPb hPD x hxinj hroot).symm
  have hbound (t : ℝ) (ht : t∈Set.Icc (-b) b) : distProd x t≤1 := by
    rw [←abs_eval_rootPoly,hP]
    change |(T.comp (C b⁻¹*X)).eval t|≤1
    rw [eval_comp,eval_mul,eval_C,eval_X]
    have hs : b⁻¹*t∈Set.Icc (-1) 1 := by
      have hh := mul_le_mul_of_nonneg_left ht.1 (inv_nonneg.mpr hb.le)
      have hh' := mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hb.le)
      simp only [mul_neg,inv_mul_cancel₀ hb.ne'] at hh hh'
      exact ⟨hh,hh'⟩
    have he : Real.cos (Real.arccos (b⁻¹*t))=b⁻¹*t := Real.cos_arccos hs.1 hs.2
    rw [←he]
    change |(Polynomial.Chebyshev.T ℝ (n:ℤ)).eval (Real.cos (Real.arccos (b⁻¹*t)))|≤1
    rw [Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  have hScaled : (rootPoly x).comp (C b*X)=T := by
    rw [hP]
    change (T.comp (C b⁻¹*X)).comp (C b*X)=T
    rw [Polynomial.comp_assoc]
    have hX : (C b⁻¹*X : ℝ[X]).comp (C b*X)=X := by
      rw [mul_comp,C_comp,X_comp,←mul_assoc,←map_mul,inv_mul_cancel₀ hb.ne',map_one,one_mul]
    rw [hX,comp_X]
  exact ⟨b,hb,x,⟨hs0,by linarith,hx,hbound⟩,hbpow,hScaled⟩

end Erdos1976Centroid
