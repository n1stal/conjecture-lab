module
public import GHRAOneBase
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical ENNReal Topology
namespace GHRAOne
variable {K : Set ℂ} {μ : Measure K}

/-- The logarithmic potential of an ordinary real density against μ. -/
def densityPotential (μ : Measure K) (f : K → ℝ) (x : K) : ℝ :=
  ∫ y, logKernel x y * f y ∂μ

def BoundedDens (f : K → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C

theorem boundedDens_memLp [IsFiniteMeasure μ] {f : K → ℝ} (hf : BoundedDens f) :
    MemLp f 2 μ := by
  obtain ⟨hf,C,hC,hb⟩:=hf
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

theorem densityPotential_measurable [SFinite μ] {f : K → ℝ} (hf : Measurable f) :
    Measurable (densityPotential μ f) := by
  have h : StronglyMeasurable (fun p : K × K => logKernel p.1 p.2 * f p.2) :=
    (measurable_logKernel.mul (hf.comp measurable_snd)).stronglyMeasurable
  exact h.integral_prod_right'.measurable

theorem densityPotential_aesm [SFinite μ] {f : K → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (densityPotential μ f) μ := by
  have h : AEStronglyMeasurable (fun p : K × K => logKernel p.1 p.2 * f p.2) (μ.prod μ) :=
    measurable_logKernel.aestronglyMeasurable.mul hf.comp_snd
  exact h.integral_prod_right'

theorem logTimes_left [IsFiniteMeasure μ] (hr : LogRows μ) {f : K → ℝ}
    (hf : Integrable f μ) :
    Integrable (fun p : K × K => logKernel p.1 p.2 * f p.1) (μ.prod μ) := by
  obtain ⟨B,hB,hr⟩:=hr
  have hm : AEStronglyMeasurable (fun p : K × K => logKernel p.1 p.2 * f p.1) (μ.prod μ) :=
    measurable_logKernel.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst
  refine (integrable_prod_iff hm).2 ⟨?_,?_⟩
  · filter_upwards [hr] with x hx
    exact hx.1.mul_const (f x)
  · refine (hf.abs.const_mul B).mono' hm.norm.integral_prod_right' ?_
    filter_upwards [hr] with x hx
    have hh : 0 ≤ ∫ y, ‖logKernel x y * f x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hh]
    simp_rw [Real.norm_eq_abs,abs_mul,integral_mul_const]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hx.2 (abs_nonneg (f x))

theorem logTimes_right [IsFiniteMeasure μ] (hr : LogRows μ) {f : K → ℝ}
    (hf : Integrable f μ) :
    Integrable (fun p : K × K => logKernel p.1 p.2 * f p.2) (μ.prod μ) := by
  apply (logTimes_left hr hf).swap.congr
  exact Eventually.of_forall fun p => by simp [Function.comp_def,logKernel_comm p.2 p.1]

/-- Absolute integrability of the full signed bilinear form, from uniform row integrals
    and the elementary inequality 2 |ab| ≤ a²+b². -/
theorem logBilinear_integrable [IsFiniteMeasure μ] (hr : LogRows μ)
    {g f : K → ℝ} (hg : MemLp g 2 μ) (hf : MemLp f 2 μ) :
    Integrable (fun p : K × K => logKernel p.1 p.2 * g p.1 * f p.2) (μ.prod μ) := by
  have h1 : Integrable (fun p : K × K => |logKernel p.1 p.2| * g p.1 ^ 2) (μ.prod μ) := by
    apply (logTimes_left hr hg.integrable_sq).abs.congr
    exact Eventually.of_forall fun p => by dsimp; rw [abs_mul, abs_of_nonneg (sq_nonneg (g p.1))]
  have h2 : Integrable (fun p : K × K => |logKernel p.1 p.2| * f p.2 ^ 2) (μ.prod μ) := by
    apply (logTimes_right hr hf.integrable_sq).abs.congr
    exact Eventually.of_forall fun p => by dsimp; rw [abs_mul, abs_of_nonneg (sq_nonneg (f p.2))]
  have hm : AEStronglyMeasurable
      (fun p : K × K => logKernel p.1 p.2 * g p.1 * f p.2) (μ.prod μ) :=
    (measurable_logKernel.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_fst).mul
      hf.aestronglyMeasurable.comp_snd
  have hmaj := (h1.add h2).mul_const (1/2:ℝ)
  refine hmaj.mono' hm (Eventually.of_forall fun p => ?_)
  simp only [Real.norm_eq_abs,abs_mul,Pi.add_apply]
  have hsq : |g p.1| * |f p.2| ≤ (g p.1 ^ 2 + f p.2 ^ 2) / 2 := by
    nlinarith [sq_nonneg (|g p.1|-|f p.2|),sq_abs (g p.1),sq_abs (f p.2)]
  have ht := mul_le_mul_of_nonneg_left hsq (abs_nonneg (logKernel p.1 p.2))
  convert ht using 1 <;> ring

theorem densityPotential_integrable [IsFiniteMeasure μ] (hr : LogRows μ)
    {f : K → ℝ} (hf : Integrable f μ) : Integrable (densityPotential μ f) μ :=
  (logTimes_right hr hf).integral_prod_left

theorem densityPotential_row_integrable {f : K → ℝ} (hf : BoundedDens f)
    {x : K} (hx : Integrable (logKernel x) μ) :
    Integrable (fun y => logKernel x y * f y) μ := by
  obtain ⟨hf,C,hC,hb⟩:=hf
  exact hx.mul_bdd (c:=C) hf.aestronglyMeasurable
    (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hb y)

theorem densityPotential_bound [IsFiniteMeasure μ] (hr : LogRows μ) {f : K → ℝ}
    (hf : BoundedDens f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂μ, |densityPotential μ f x| ≤ C := by
  obtain ⟨B,hB,hr⟩:=hr
  obtain ⟨hfm,D,hD,hb⟩:=hf
  refine ⟨B*D,mul_nonneg hB hD,?_⟩
  filter_upwards [hr] with x hx
  have hInt := densityPotential_row_integrable (μ:=μ) ⟨hfm,D,hD,hb⟩ hx.1
  calc
    |densityPotential μ f x| ≤ ∫ y, |logKernel x y * f y| ∂μ := by
      simpa [densityPotential,Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ:=μ) (fun y => logKernel x y * f y))
    _ ≤ ∫ y, |logKernel x y| * D ∂μ := by
      apply integral_mono_ae hInt.abs (hx.1.abs.mul_const D)
      exact Eventually.of_forall fun y => by
        dsimp
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)
    _ ≤ B*D := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hx.2 hD

theorem densityPotential_memLp [IsFiniteMeasure μ] (hr : LogRows μ)
    {f : K → ℝ} (hf : BoundedDens f) : MemLp (densityPotential μ f) 2 μ := by
  obtain ⟨C,hC,hb⟩:=densityPotential_bound hr hf
  exact MemLp.of_bound (densityPotential_measurable (μ:=μ) hf.1).aestronglyMeasurable C
    (by simpa [Real.norm_eq_abs] using hb)

theorem densityPotential_add_ae (hr : LogRows μ) {f g : K → ℝ}
    (hf : BoundedDens f) (hg : BoundedDens g) :
    densityPotential μ (fun x => f x + g x) =ᵐ[μ]
      (fun x => densityPotential μ f x + densityPotential μ g x) := by
  obtain ⟨B,hB,hr⟩:=hr
  filter_upwards [hr] with x hx
  unfold densityPotential
  simp_rw [mul_add]
  exact integral_add (densityPotential_row_integrable hf hx.1) (densityPotential_row_integrable hg hx.1)

theorem densityPotential_mul (f : K → ℝ) (a : ℝ) (x : K) :
    densityPotential μ (fun y => a * f y) x = a * densityPotential μ f x := by
  unfold densityPotential
  rw [←integral_const_mul]
  congr 1
  funext y
  ring

theorem densityPotential_pair [IsFiniteMeasure μ] (hr : LogRows μ)
    {g f : K → ℝ} (hg : MemLp g 2 μ) (hf : MemLp f 2 μ) :
    (∫ x, g x * densityPotential μ f x ∂μ) =
      ∫ p : K × K, logKernel p.1 p.2 * g p.1 * f p.2 ∂(μ.prod μ) := by
  rw [integral_prod _ (logBilinear_integrable hr hg hf)]
  congr 1
  funext x
  unfold densityPotential
  rw [←integral_const_mul]
  congr 1
  funext y
  ring

theorem densityPotential_pair_swap [IsFiniteMeasure μ] (hr : LogRows μ)
    {g f : K → ℝ} (hg : MemLp g 2 μ) (hf : MemLp f 2 μ) :
    (∫ x, g x * densityPotential μ f x ∂μ) =
      ∫ x, f x * densityPotential μ g x ∂μ := by
  rw [densityPotential_pair hr hg hf,densityPotential_pair hr hf hg]
  rw [← integral_prod_swap (fun p : K × K => logKernel p.1 p.2 * f p.1 * g p.2)]
  congr 1
  funext p
  change logKernel p.1 p.2 * g p.1 * f p.2 = logKernel p.2 p.1 * f p.2 * g p.1
  rw [logKernel_comm p.2 p.1]
  ring

theorem densityPotential_mean_zero [IsFiniteMeasure μ] (hr : LogRows μ)
    (hU : ∀ᵐ x ∂μ, logPotential μ x = 0)
    {f : K → ℝ} (hf : Integrable f μ) :
    (∫ x, densityPotential μ f x ∂μ) = 0 := by
  calc
    _ = ∫ p : K × K, logKernel p.1 p.2 * f p.2 ∂(μ.prod μ) :=
      (integral_prod _ (logTimes_right hr hf)).symm
    _ = ∫ y, (∫ x, logKernel y x ∂μ) * f y ∂μ := by
      rw [integral_prod_symm _ (logTimes_right hr hf)]
      congr 1
      funext y
      rw [←integral_mul_const]
      congr 1
      funext x
      rw [logKernel_comm x y]
    _ = 0 := by
      calc
        _ = ∫ _x : K, (0:ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hU] with x hx
          simp [logPotential] at hx
          rw [hx,zero_mul]
        _ = 0 := by simp

end GHRAOne
