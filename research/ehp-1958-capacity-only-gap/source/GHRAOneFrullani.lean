module
public import GHRAOneBase
public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set
open scoped Topology Classical

def frullaniKernel (d t : ℝ) : ℝ :=
  (Real.exp (-t) - Real.exp (-(d^2)*t))/t

theorem measurable_frullaniKernel :
    Measurable (fun dt : ℝ × ℝ => frullaniKernel dt.1 dt.2) := by
  unfold frullaniKernel
  exact (measurable_snd.neg.exp.sub ((measurable_fst.pow_const (2:ℕ)).neg.mul measurable_snd).exp).div
    measurable_snd

private theorem measurable_frullaniRow (d : ℝ) : Measurable (frullaniKernel d) :=
  measurable_frullaniKernel.comp (measurable_const.prodMk measurable_id)

/-- The logarithmic Frullani kernel's singularity at zero is removable
in the sense of a uniform real bound on the whole positive half-line. -/
theorem frullani_near_bound (d : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖frullaniKernel d t‖ ≤ |d^2-1| := by
  have bound : ∀ x ∈ Iic (0:ℝ), ‖deriv Real.exp x‖ ≤ (1:ℝ) := by
    intro x hx
    rw [Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos x),← Real.exp_zero]
    exact Real.exp_le_exp.mpr hx
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (s:=Iic (0:ℝ)) (f:=Real.exp) (fun x _=>Real.differentiable_exp x) bound
    (convex_Iic (0:ℝ))
    (show -(d^2)*t ∈ Iic (0:ℝ) from mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg d)) ht.le)
    (show -t ∈ Iic (0:ℝ) from neg_nonpos.mpr ht.le)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul] at h
  rw [show -t - -(d^2)*t = (d^2-1)*t by ring,abs_mul,abs_of_pos ht] at h
  rw [Real.norm_eq_abs,frullaniKernel,abs_div,abs_of_pos ht]
  exact (div_le_iff₀ ht).2 h

/-- Integrable exponential majorant at infinity. -/
theorem frullani_tail_bound (d : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    ‖frullaniKernel d t‖ ≤ Real.exp (-t) + Real.exp (-(d^2)*t) := by
  have htpos : 0 < t := zero_lt_one.trans_le ht
  rw [Real.norm_eq_abs,frullaniKernel,abs_div,abs_of_pos htpos]
  have he : |Real.exp (-t) - Real.exp (-(d^2)*t)| ≤
      Real.exp (-t) + Real.exp (-(d^2)*t) := by
    calc
      _ ≤ |Real.exp (-t)| + |Real.exp (-(d^2)*t)| := abs_sub _ _
      _ = _ := congrArg₂ (· + ·) (abs_of_pos (Real.exp_pos _)) (abs_of_pos (Real.exp_pos _))
  apply (div_le_iff₀ htpos).2
  exact he.trans (by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left ht (by positivity :
        0 ≤ Real.exp (-t)+Real.exp (-(d^2)*t)))

theorem frullani_integrable (d : ℝ) (hd : 0 < d) :
    IntegrableOn (frullaniKernel d) (Ioi 0) := by
  have hnear : IntegrableOn (fun _ : ℝ=>|d^2-1|) (Ioc 0 (1:ℝ)) := by
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have hn : IntegrableOn (frullaniKernel d) (Ioc 0 (1:ℝ)) :=
    Integrable.mono' hnear (measurable_frullaniRow d).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono (fun _ ht=>frullani_near_bound d ht.1))
  have htail₁ : IntegrableOn (fun t : ℝ=>Real.exp (-t)) (Ioi (1:ℝ)) :=
    integrableOn_exp_neg_Ioi 1
  have htail₂ : IntegrableOn (fun t : ℝ=>Real.exp (-(d^2)*t)) (Ioi (1:ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (pow_pos hd 2)) 1
  have ht : IntegrableOn (frullaniKernel d) (Ioi (1:ℝ)) :=
    Integrable.mono' (htail₁.add htail₂) (measurable_frullaniRow d).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono (fun _ ht=>frullani_tail_bound d ht.le))
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1)]
  exact hn.union ht

/-- Frullani identity using the original improper Lebesgue integral. -/
theorem frullani_integral (d : ℝ) (hd : 0 < d) :
    (∫ t in Ioi (0:ℝ), frullaniKernel d t) = 2*Real.log d := by
  let f : ℝ → ℝ := fun t => Real.exp (-t)
  have fc : Continuous f := Real.continuous_exp.comp continuous_neg
  have hfi : LocallyIntegrableOn f (Ioi (0:ℝ)) :=
    fc.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have h0' : Tendsto f (𝓝 (0:ℝ)) (𝓝 (f 0)) := fc.continuousAt
  have h0 : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [f] using h0'.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hinfty : Tendsto f atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hf : (fun t : ℝ => t⁻¹ • (f (1*t) - f ((d^2)*t))) = frullaniKernel d := by
    funext t
    simp [f,frullaniKernel,smul_eq_mul,neg_mul,div_eq_mul_inv,mul_comm]
  have hInt : IntegrableOn (fun t : ℝ => t⁻¹ • (f (1*t) - f ((d^2)*t))) (Ioi 0) := by
    rw [hf]
    exact frullani_integrable d hd
  have h := Frullani.integral_Ioi_eq hfi (a:=1) (b:=d^2) one_pos
    (pow_pos hd 2) h0 hinfty hInt
  rw [hf] at h
  simpa [Real.log_pow,smul_eq_mul] using h

/-- Absolute Frullani integral: the sign is constant for fixed d>0. -/
theorem frullani_kernel_abs (d : ℝ) (hd : 0 < d) :
    IntegrableOn (frullaniKernel d) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), frullaniKernel d t)=2*Real.log d ∧
    (∫ t in Ioi (0:ℝ), |frullaniKernel d t|)=2*|Real.log d| := by
  have hI := frullani_integral d hd
  refine ⟨frullani_integrable d hd,hI,?_⟩
  by_cases h : d≤1
  · have hsign : ∀ t>0, frullaniKernel d t≤0 := by
      intro t ht
      have hle : d^2≤1 := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr h)]
      have hm := mul_le_mul_of_nonneg_right (neg_le_neg hle) ht.le
      have hExp : Real.exp (-t) ≤ Real.exp (-(d^2)*t) :=
        Real.exp_le_exp.mpr (by linarith [hm])
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hExp) ht.le
    calc
      (∫ t in Ioi (0:ℝ), |frullaniKernel d t|) =
          ∫ t in Ioi (0:ℝ), -frullaniKernel d t :=
        integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
          (fun t ht => abs_of_nonpos (hsign t ht)))
      _ = -(∫ t in Ioi (0:ℝ), frullaniKernel d t) := integral_neg _
      _ = 2*|Real.log d| := by rw [hI,abs_of_nonpos (Real.log_nonpos hd.le h)]; ring
  · have h' : 1 < d := lt_of_not_ge h
    have hsign : ∀ t>0, 0≤frullaniKernel d t := by
      intro t ht
      have hle : 1≤d^2 := by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr h'.le)]
      have hm := mul_le_mul_of_nonneg_right (neg_le_neg hle) ht.le
      have hExp : Real.exp (-(d^2)*t) ≤ Real.exp (-t) :=
        Real.exp_le_exp.mpr (by linarith [hm])
      exact div_nonneg (sub_nonneg.mpr hExp) ht.le
    calc
      (∫ t in Ioi (0:ℝ), |frullaniKernel d t|) =
          ∫ t in Ioi (0:ℝ), frullaniKernel d t :=
        integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono
          (fun t ht => abs_of_nonneg (hsign t ht)))
      _ = 2*|Real.log d| := by rw [hI,abs_of_nonneg (Real.log_nonneg h'.le)]

#print axioms frullani_kernel_abs
end GHRAOne
