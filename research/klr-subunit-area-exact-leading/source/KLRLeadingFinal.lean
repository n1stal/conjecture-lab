module
public import KLRLeadingExtrema

@[expose] public section
noncomputable section

namespace KLR2025
open Polynomial Finset MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal Topology

/-- Full sharp leading asymptotic at every fixed subunit level, with
actual complex plane Lebesgue area and arbitrary unit-disk roots. -/
theorem klr_fixed_subunit_exact_leading {t:ℝ}(ht:0<t)(ht1:t<1):
    Tendsto (fun n:ℕ => (n:ℝ)*diskMinimumArea n t) atTop
      (𝓝 (-Real.pi*Real.log (1-t^2))) := by
  classical
  change Tendsto (fun n:ℕ => (n:ℝ)*diskMinimumArea n t) atTop
    (𝓝 (leadingConstant t))
  let ε : ℕ→ℝ := fun n => ((n:ℝ)+1)⁻¹^2
  have hε (n:ℕ) : 0<ε n := by unfold ε; positivity
  have hchoose (n:ℕ) := exists_disk_approx_min n t (hε n)
  choose a hunit ha using hchoose
  have hsmall (n:ℕ) :
      (n:ℝ)*ε n≤((n:ℝ)+1)⁻¹ := by
    have hN : 0<(n:ℝ)+1:=by positivity
    have hh : ε n = ((n:ℝ)+1)⁻¹ * ((n:ℝ)+1)⁻¹ := by simp [ε,pow_two]
    rw [hh,←mul_assoc]
    have hn1 : (n:ℝ)*((n:ℝ)+1)⁻¹≤1 := by
      rw [←div_eq_mul_inv]
      exact (div_le_one hN).mpr (by linarith)
    simpa using mul_le_mul_of_nonneg_right hn1 (inv_nonneg.mpr hN.le)
  have hsmall' (n:ℕ) : (n:ℝ)*ε n≤1 := by
    apply (hsmall n).trans
    have hnn : (0:ℝ)≤n := Nat.cast_nonneg n
    exact inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨B,hB⟩ := diskMinimumArea_order_upper ht ht1
  have hbounded :
      ∀ᶠ n:ℕ in atTop,(n:ℝ)*evalLemArea (rootPolynomial (a n)) t≤B+1 := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hM := mul_le_mul_of_nonneg_left (ha n).le (Nat.cast_nonneg n)
    rw [mul_add] at hM
    linarith[hB n (by omega),hsmall' n]
  have hδ : Tendsto (fun n:ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  apply tendsto_order.mpr
  constructor
  · intro L hL
    let M := (L+leadingConstant t)/2
    have hLM : L<M:=by unfold M;linarith
    have hM : M<leadingConstant t:=by unfold M;linarith
    have hlower := leading_eventual_lower ht ht1 a hunit hbounded hM
    have herr := (tendsto_order.mp hδ).2 (M-L) (sub_pos.mpr hLM)
    filter_upwards [hlower,herr] with n hnL hnErr
    have hA := mul_le_mul_of_nonneg_left (ha n).le (Nat.cast_nonneg n)
    rw [mul_add] at hA
    linarith [hsmall n]
  · intro U hU
    filter_upwards [leading_unity_eventual_strict ht ht1 hU] with n hn
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((diskMinimumArea_le_circle n t).trans (circleMinimumArea_le_unity n t))
      (Nat.cast_nonneg n)) hn

/-- Exactly the same leading constant holds when all roots are required to
lie on the unit circle, rather than merely in the disk. -/
theorem klr_fixed_subunit_exact_leading_circle {t:ℝ}(ht:0<t)(ht1:t<1):
    Tendsto (fun n:ℕ => (n:ℝ)*circleMinimumArea n t) atTop
      (𝓝 (-Real.pi*Real.log (1-t^2))) := by
  change Tendsto (fun n:ℕ => (n:ℝ)*circleMinimumArea n t) atTop
    (𝓝 (leadingConstant t))
  have hD := klr_fixed_subunit_exact_leading ht ht1
  apply tendsto_order.mpr
  constructor
  · intro L hL
    filter_upwards [(tendsto_order.mp hD).1 L hL] with n hn
    exact hn.trans_le (mul_le_mul_of_nonneg_left
      (diskMinimumArea_le_circle n t) (Nat.cast_nonneg n))
  · intro U hU
    filter_upwards [leading_unity_eventual_strict ht ht1 hU] with n hn
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (circleMinimumArea_le_unity n t) (Nat.cast_nonneg n)) hn

#print axioms leading_exact_area_formula
#print axioms leading_kernel_integral
#print axioms klr_fixed_subunit_exact_leading
#print axioms klr_fixed_subunit_exact_leading_circle
end KLR2025
