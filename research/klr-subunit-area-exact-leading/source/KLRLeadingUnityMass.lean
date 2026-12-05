module
public import KLRLeadingArea
public import KLRUpper

@[expose] public section
noncomputable section

namespace KLR2025
open Polynomial Finset MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal

/-- Pointwise sharp inverse-fibre mass for the genuine roots-of-unity model,
bounded by a fixed multiplicative radius of the preimages. -/
theorem leading_unity_mass {n:ℕ}(hn:0<n){t u:ℝ}(ht:0<t)(ht1:t<1)
    (hu:0<u)(hpow:1+t≤u^n)
    {w:ℂ}(hw:‖w‖<t)(hreg:RegularValue (X^n-1:Polynomial ℂ) w):
    fiberDensity (X^n-1:Polynomial ℂ) w ≤
      ENNReal.ofReal (u^2/(n:ℝ)*(‖(-1:ℂ)-w‖)⁻¹^2) := by
  let P : Polynomial ℂ := X^n-1
  have hP : P.Monic := by
    simpa [P] using monic_X_pow_sub_C (1:ℂ) hn.ne'
  have hd : P.natDegree=n := by
    simpa [P] using (natDegree_X_pow_sub_C (n:=n) (1:ℂ))
  let S := fiberRoots P w
  have hcard : S.card=n := fiberRoots_reg_card hP hd hn hreg
  have hN : (0:ℝ)<n:=by exact_mod_cast hn
  have hy : ‖w+1‖<1+t := by
    have h := norm_add_le w (1:ℂ)
    rw [norm_one] at h
    linarith
  have hy0 : 0<‖w+1‖ := by
    have h:=near_one_norm_bounds ht1 (y:=w+1) (by simpa using hw)
    exact h.1
  have hsum (z:ℂ)(hz:z∈S):
      (‖P.derivative.eval z‖)⁻¹^2 ≤
        u^2/((n:ℝ)^2*‖w+1‖^2) := by
    have hr := (mem_fiberRoots hP hd hn).mp hz
    have hroot : z^n=w+1 := by
      change (X^n-1:Polynomial ℂ).eval z=w at hr
      simpa [eval_sub,eval_pow,sub_eq_iff_eq_add] using hr
    have hzn : ‖z‖^n=‖w+1‖ := by rw [←norm_pow,hroot]
    have hzu : ‖z‖≤u := by
      by_contra! h
      have hlt:=pow_lt_pow_left₀ h hu.le hn.ne'
      rw [hzn] at hlt
      linarith
    have hder : P.derivative.eval z=(n:ℂ)*z^(n-1) := by
      simp [P,derivative_sub,derivative_X_pow]
    have hmul : z*P.derivative.eval z=(n:ℂ)*(w+1) := by
      rw [hder,mul_left_comm,←pow_succ']
      have he:n-1+1=n:=by omega
      rw [he,hroot]
    have hm := congrArg norm hmul
    simp only [norm_mul,Complex.norm_natCast] at hm
    have hd0 : 0<‖P.derivative.eval z‖ := norm_pos_iff.mpr (hreg z hr)
    have hInv : (‖P.derivative.eval z‖)⁻¹ =
        ‖z‖ / ((n:ℝ)*‖w+1‖) := by
      field_simp [hd0.ne',hN.ne',hy0.ne']
      <;> nlinarith
    rw [hInv,div_pow,mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzu 2)
      (by positivity)
  change (∑ z∈S, inverseWeight P z)≤_
  have hsum' : (∑ z∈S,(‖P.derivative.eval z‖)⁻¹^2) ≤
      u^2/(n:ℝ)*(‖(-1:ℂ)-w‖)⁻¹^2 := by
    calc
      _ ≤ ∑ z∈S, u^2/((n:ℝ)^2*‖w+1‖^2) := Finset.sum_le_sum hsum
      _ = _ := by
        rw [Finset.sum_const,hcard,nsmul_eq_mul]
        have he : ‖(-1:ℂ)-w‖=‖w+1‖ := by
          rw [←norm_neg]
          congr 1
          ring
        rw [he]
        field_simp [hN.ne',hy0.ne']
  unfold inverseWeight
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hsum'

end KLR2025
