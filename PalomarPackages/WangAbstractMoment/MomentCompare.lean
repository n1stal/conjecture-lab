module
public import MomentNorm
public import MomentTailL1
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section
open Polynomial Real Set MeasureTheory
namespace WangMomentSharp

noncomputable def scaledCheb (n:ℕ)(L:ℝ):ℝ[X] :=
  (Chebyshev.T ℝ n).comp (C (2/L)*X-C 1)

theorem scaledCheb_data (n:ℕ)(L:ℝ)(hL:0<L) :
    (scaledCheb n L).natDegree=n ∧
    (scaledCheb n L).leadingCoeff=2^(n-1)*(2/L)^n := by
  have h2 : (2:ℝ)/L ≠ 0 := by positivity
  have hdeg : (C (2/L)*X-C (1:ℝ)).natDegree=1 := by
    have hd : (C (2/L)*X : ℝ[X]).natDegree=1 := by
      rw [natDegree_mul, natDegree_C,natDegree_X,zero_add]
      · exact C_ne_zero.mpr h2
      · exact X_ne_zero
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hd,natDegree_C]; decide),hd]
  have hlc : (C (2/L)*X-C (1:ℝ)).leadingCoeff=2/L := by
    rw [leadingCoeff_sub_of_degree_lt]
    · simp
    · rw [degree_eq_natDegree (show C (2/L)*X ≠ 0 from mul_ne_zero (C_ne_zero.mpr h2) X_ne_zero)]
      rw [natDegree_mul (C_ne_zero.mpr h2) X_ne_zero]
      simp
  constructor
  · rw [scaledCheb,natDegree_comp,hdeg,Chebyshev.natDegree_T,Int.natAbs_natCast,mul_one]
  · rw [scaledCheb,leadingCoeff_comp (by rw [hdeg]; decide),hlc,Chebyshev.leadingCoeff_T,Chebyshev.natDegree_T,Int.natAbs_natCast]

theorem scaledCheb_abs (n:ℕ)(L:ℝ)(hL:0<L)(x:ℝ)(hx:x∈Icc 0 L) :
    |(scaledCheb n L).eval x|≤1 := by
  rw [scaledCheb,eval_comp,eval_sub,eval_mul,eval_C,eval_X,eval_C]
  have h1 : -1≤2/L*x-1 := by nlinarith [mul_nonneg (show 0≤2/L by positivity) hx.1]
  have h2 : 2/L*x-1≤1 := by
    have h := mul_le_mul_of_nonneg_left hx.2 (show 0≤2/L by positivity)
    rw [div_mul_cancel₀ _ hL.ne'] at h
    linarith
  rw [← Real.cos_arccos h1 h2,Chebyshev.T_real_cos]
  exact abs_cos_le_one _

noncomputable def monicCheb (n:ℕ)(L:ℝ):ℝ[X] :=
  C ((scaledCheb n L).leadingCoeff)⁻¹ * scaledCheb n L

theorem monicCheb_spec (n:ℕ)(hn:1≤n)(L:ℝ)(hL:0<L) :
    (monicCheb n L).Monic ∧ (monicCheb n L).natDegree=n ∧
    (∀ x∈Icc 0 L, |(monicCheb n L).eval x|≤2*(L/4)^n) := by
  obtain ⟨hd,hl⟩:=scaledCheb_data n L hL
  have hl0 : 0<(scaledCheb n L).leadingCoeff := by rw [hl]; positivity
  have hne : (scaledCheb n L).leadingCoeff ≠ 0 := hl0.ne'
  have hpos : 0<2*(L/4)^n := by positivity
  have hscale : ((scaledCheb n L).leadingCoeff)⁻¹ = 2*(L/4)^n := by
    rw [hl]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [Nat.succ_sub_one, pow_succ (2/L), pow_succ (L/4), div_pow, div_pow, show (4:ℝ)^m=2^m*2^m by rw [←mul_pow]; norm_num]
    field_simp
    ring
  refine ⟨?_,?_,?_⟩
  · unfold Monic monicCheb
    rw [leadingCoeff_mul',leadingCoeff_C,inv_mul_cancel₀ hne]
    simp [hne]
  · rw [monicCheb,natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero hne)),hd]
  · intro x hx
    rw [monicCheb,eval_mul,eval_C,abs_mul,hscale,abs_of_pos hpos]
    exact mul_le_of_le_one_right hpos.le (scaledCheb_abs n L hL x hx)
#print axioms monicCheb_spec
end WangMomentSharp
