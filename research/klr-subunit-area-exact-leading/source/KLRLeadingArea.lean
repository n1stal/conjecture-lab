module
public import KLRLeadingFiberTsum
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section
noncomputable section

namespace KLR2025
open Polynomial Complex MeasureTheory Set Filter Finset
open scoped BigOperators Classical ENNReal Function

/-- The density of actual inverse fibres, counted once at each regular
preimage. Critical values are null and hence need no special weight. -/
def fiberDensity (P : Polynomial ℂ) (w : ℂ) : ℝ≥0∞ :=
  ∑ z ∈ fiberRoots P w, inverseWeight P z

/-- Exact planar area formula for the genuine polynomial lemniscate. -/
theorem leading_exact_area_formula {P : Polynomial ℂ} {n : ℕ}
    (hP : P.Monic) (hd : P.natDegree=n) (hn : 0<n) (t : ℝ) :
    volume (evalLemSet P t) = ∫⁻ w in Metric.ball (0:ℂ) t, fiberDensity P w ∂volume := by
  classical
  obtain ⟨B,hB,hdisj,hcover,hinj⟩ := leading_polynomial_partition P t
  have hsub (j : ℕ) : B j ⊆ {z | ‖P.eval z‖ < t ∧ P.derivative.eval z≠0} := by
    rw [←hcover]
    exact subset_iUnion B j
  have hpiece (j : ℕ) := leading_piece_weight P (hB j) (hinj j)
    (fun z hz => (hsub j hz).2)
  choose g hgme hg hg0 hgi using hpiece
  let W : ℂ → ℝ≥0∞ := fun w => ∑' j, g j w
  have hfull : volume (evalLemSet P t) = ∫⁻ w, W w ∂volume := by
    unfold W
    rw [lintegral_tsum (fun j => (hgme j).aemeasurable)]
    simp_rw [hgi]
    rw [←measure_iUnion hdisj hB,hcover]
    have hnull : volume {z:ℂ| P.derivative.eval z=0}=0 :=
      (leading_critical_finite P (show 0<P.natDegree by simpa [hd] using hn)).measure_zero _
    have heq : {z:ℂ|‖P.eval z‖<t ∧ P.derivative.eval z≠0}=
        evalLemSet P t \ {z:ℂ| P.derivative.eval z=0} := by
      ext z
      rfl
    rw [heq,measure_sdiff_null hnull]
  have hW0 (w : ℂ) (hw : w ∉ Metric.ball (0:ℂ) t) : W w=0 := by
    have hnorm : ¬‖w‖<t := by
      simpa only [Metric.mem_ball,dist_zero_right] using hw
    have hzero : ∀ j, g j w=0 := by
      intro j
      apply hg0
      rintro ⟨z,hz,rfl⟩
      exact hnorm (hsub j hz).1
    simp [W,hzero]
  have hrestrict : (∫⁻ w, W w ∂volume) =
      ∫⁻ w in Metric.ball (0:ℂ) t, W w ∂volume := by
    rw [←lintegral_indicator Metric.isOpen_ball.measurableSet]
    apply congrArg (fun f : ℂ → ℝ≥0∞ => ∫⁻ w, f w ∂volume)
    funext w
    by_cases hw : w∈Metric.ball (0:ℂ) t
    · simp [hw]
    · simp [hw,hW0 w hw]
  rw [hfull,hrestrict]
  apply setLIntegral_congr_fun_ae Metric.isOpen_ball.measurableSet
  filter_upwards [leading_regular_ae P (show 0<P.natDegree by simpa [hd] using hn)] with w hwreg hw
  have hw' : ‖w‖<t := by
    simpa only [Metric.mem_ball,dist_zero_right] using hw
  exact leading_fiber_tsum hP hd hn hdisj hcover hinj hg hg0 hw' hwreg

/-- A pointwise lower bound on actual regular inverse fibres integrates with
constant one; unlike packing estimates, no geometric factor is lost. -/
theorem leading_area_lower_lintegral {P : Polynomial ℂ} {n : ℕ}
    (hP : P.Monic) (hd : P.natDegree=n) (hn : 0<n) {t : ℝ}
    {f : ℂ → ℝ≥0∞}
    (hf : ∀ w, ‖w‖<t → RegularValue P w → f w≤fiberDensity P w) :
    (∫⁻ w in Metric.ball (0:ℂ) t, f w ∂volume) ≤ volume (evalLemSet P t) := by
  rw [leading_exact_area_formula hP hd hn t]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (leading_regular_ae P (show 0<P.natDegree by simpa [hd] using hn)),
    self_mem_ae_restrict Metric.isOpen_ball.measurableSet] with w hwreg hw
  exact hf w (by simpa only [Metric.mem_ball,dist_zero_right] using hw) hwreg

theorem leading_area_upper_lintegral {P : Polynomial ℂ} {n : ℕ}
    (hP : P.Monic) (hd : P.natDegree=n) (hn : 0<n) {t : ℝ}
    {f : ℂ → ℝ≥0∞}
    (hf : ∀ w, ‖w‖<t → RegularValue P w → fiberDensity P w≤f w) :
    volume (evalLemSet P t) ≤ ∫⁻ w in Metric.ball (0:ℂ) t, f w ∂volume := by
  rw [leading_exact_area_formula hP hd hn t]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (leading_regular_ae P (show 0<P.natDegree by simpa [hd] using hn)),
    self_mem_ae_restrict Metric.isOpen_ball.measurableSet] with w hwreg hw
  exact hf w (by simpa only [Metric.mem_ball,dist_zero_right] using hw) hwreg

end KLR2025
