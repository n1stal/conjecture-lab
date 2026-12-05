module
public import KLRLeadingCauchy
public import KLRLeadingArea
public import KLRLeadingKernelIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section

namespace KLR2025
open Polynomial Finset MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal

def leadingConstant (t : ℝ) : ℝ := -Real.pi*Real.log (1-t^2)

theorem leadingConstant_pos {t:ℝ} (ht:0<t) (ht1:t<1) :
    0<leadingConstant t := by
  have harg : 0<1-t^2 := by nlinarith
  have hl := Real.log_neg harg (show 1-t^2<1 by nlinarith)
  unfold leadingConstant
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr Real.pi_pos) hl

/-- Quantitative lower bound from exclusion of preimages in an interior
compact disk. The constant is exact at the inverse-Jacobian step. -/
theorem leading_lower_from_exclusion {n:ℕ}{a:Fin n→ℂ}
    (hn:0<n)(ha:∀i,‖a i‖≤1){s t r:ℝ}
    (hs:0<s)(hst:s≤t)(ht1:t<1)(hr:0<r)
    (hfar:∀z:ℂ,‖z‖≤r→s<‖(rootPolynomial a).eval z‖) :
    r^2*leadingConstant s ≤ (n:ℝ)*evalLemArea (rootPolynomial a) t := by
  let P := rootPolynomial a
  let v := P.eval 0
  let c : ℝ := r^2/(n:ℝ)
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hc : 0≤c := by positivity
  have hsv : s<‖v‖ := hfar 0 (by simp [hr.le])
  have hv1 : ‖v‖≤1 := by
    unfold v P
    rw [rootPolynomial_norm]
    calc
      _ ≤ ∏ i:Fin n,(1:ℝ):=by
        apply Finset.prod_le_prod₀
        · intro i hi; positivity
        · intro i hi; simpa using ha i
      _ = 1 := by simp
  let K : ℂ → ℝ := fun w => (‖v-w‖)⁻¹^2
  have hpoint (w:ℂ) (hw:‖w‖<s) (hreg:RegularValue P w) :
      ENNReal.ofReal (c*K w) ≤ fiberDensity P w := by
    have hC : P.eval 0 ≠ w := by
      intro he
      change s<‖P.eval 0‖ at hsv
      rw [he] at hsv
      linarith
    have houter (z:ℂ) (hz:P.eval z=w) : r≤‖z‖ := by
      by_contra! h
      have hbad := hfar z h.le
      change s<‖P.eval z‖ at hbad
      rw [hz] at hbad
      linarith
    have hM := leading_fiber_mass (rootPolynomial_monic a)
      (rootPolynomial_degree a) hn hr hreg hC houter
    have he : c*K w = r^2/((n:ℝ)*‖P.eval 0-w‖^2) := by
      dsimp[c,K,v]
      rw [inv_pow,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
      ring
    unfold fiberDensity inverseWeight
    rw [he,←ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hM
  have hL:=leading_area_lower_lintegral (rootPolynomial_monic a)
    (rootPolynomial_degree a) hn hpoint
  have hint:IntegrableOn (fun w=>c*K w) (Metric.ball (0:ℂ) s) :=
    (leading_kernel_integrable hs hsv).const_mul c
  have hynn : 0 ≤ᵐ[(volume : Measure ℂ).restrict (Metric.ball 0 s)] (fun w=>c*K w) :=
    Eventually.of_forall (fun _ => mul_nonneg hc (sq_nonneg _))
  rw [←ofReal_integral_eq_lintegral_ofReal hint hynn,integral_const_mul] at hL
  have hI : (∫ w in Metric.ball (0:ℂ) s, K w) =
      -Real.pi*Real.log (1-s^2/‖v‖^2) := leading_kernel_integral hs hsv
  rw [hI] at hL
  have hfin : volume (evalLemSet P s)≠⊤ :=
    evalLemSet_disk_finite ha (hst.trans ht1.le)
  have hpos : 0<1-s^2/‖v‖^2 := by
    apply sub_pos.mpr
    have hv : 0<‖v‖:=hs.trans hsv
    apply (div_lt_one (sq_pos_of_pos hv)).mpr
    exact (sq_lt_sq₀ hs.le hv.le).mpr hsv
  have harg : 1-s^2/‖v‖^2≤1-s^2 := by
    have hv0:0<‖v‖:=hs.trans hsv
    have hq:(‖v‖^2)≤1:=by simpa using pow_le_pow_left₀ (norm_nonneg v) hv1 2
    have hf : s^2≤s^2/‖v‖^2 :=
      (le_div_iff₀ (sq_pos_of_pos hv0)).mpr (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hq (sq_nonneg s))
    linarith
  have hlog := Real.log_le_log hpos harg
  have hlg : leadingConstant s≤ -Real.pi*Real.log (1-s^2/‖v‖^2) := by
    unfold leadingConstant
    nlinarith [mul_le_mul_of_nonneg_left hlog Real.pi_pos.le]
  have hcs : 0≤c*(-Real.pi*Real.log (1-s^2/‖v‖^2)) := by
    have hlo := (leadingConstant_pos hs (hst.trans_lt ht1)).le.trans hlg
    exact mul_nonneg hc hlo
  have hreal := ENNReal.toReal_mono hfin hL
  rw [ENNReal.toReal_ofReal hcs] at hreal
  change c*(-Real.pi*Real.log (1-s^2/‖v‖^2)) ≤ evalLemArea P s at hreal
  have h1 := (mul_le_mul_of_nonneg_left hlg hc).trans hreal
  have h2 := mul_le_mul_of_nonneg_left h1 hnR.le
  have he : (n:ℝ)*(c*leadingConstant s)=r^2*leadingConstant s := by
    unfold c
    field_simp [hnR.ne']
  rw [he] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left
    (evalLemArea_mono hst (evalLemSet_disk_finite ha ht1.le)) hnR.le)

end KLR2025
