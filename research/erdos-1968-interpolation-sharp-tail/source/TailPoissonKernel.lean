module
public import TailHalfplaneKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter MeasureTheory Finset
open scoped BigOperators Classical ENNReal Topology Interval

theorem pk_pos {a:ℝ} (ha:0<a) (t:ℝ) : 0<poissonKernel a t :=
  poissonKernel_pos ha t

theorem pk_nonneg {a:ℝ} (ha:0<a) (t:ℝ) : 0≤poissonKernel a t :=
  poissonKernel_nonneg ha.le t

theorem pk_even (a t:ℝ) : poissonKernel a (-t)=poissonKernel a t :=
  poissonKernel_even a t

theorem pk_continuous {a:ℝ} (ha:0<a) : Continuous (poissonKernel a) :=
  poissonKernel_continuous ha

theorem pk_le {a:ℝ} (ha:0<a) (t:ℝ) :
    poissonKernel a t ≤ 1/(Real.pi*a) := by
  unfold poissonKernel
  have hp : 0<Real.pi:=Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hp.le (sq_nonneg t)]

theorem poisson_shift_integrable {a:ℝ} (ha:0<a) (x:ℝ) :
    Integrable (fun y:ℝ=>poissonKernel a (x-y)) :=
  poissonKernel_translate_integrable ha x

theorem poisson_shift_mass {a:ℝ} (ha:0<a) (x:ℝ) :
    (∫ y:ℝ,poissonKernel a (x-y))=1 :=
  poissonKernel_translate_integral ha x

theorem poisson_integrable {a:ℝ} (ha:0<a) : Integrable (poissonKernel a) :=
  poissonKernel_integrable ha

theorem poisson_mass {a:ℝ} (ha:0<a) : (∫ y:ℝ,poissonKernel a y)=1 :=
  poissonKernel_integral ha

theorem integral_poisson_Icc {a u v:ℝ} (ha:0<a) (huv:u≤v) :
    (∫ x in Icc u v,poissonKernel a x)=
      (Real.arctan (v/a)-Real.arctan (u/a))/Real.pi := by
  simpa only [sub_zero] using poisson_interval_integral a 0 u v ha huv

theorem poisson_mass_zero_one {a:ℝ} (ha:0<a) (ha1:a≤1) :
    1/4≤∫ x in Icc (0:ℝ) 1,poissonKernel a x := by
  rw [integral_poisson_Icc ha zero_le_one,zero_div,Real.arctan_zero,sub_zero]
  have h := Real.arctan_le_arctan_iff.mpr (show 1≤1/a from
    (le_div_iff₀ ha).2 (by linarith))
  rw [Real.arctan_one] at h
  exact (le_div_iff₀ Real.pi_pos).2 (by linarith)

/-- Outside a centered interval the Cauchy mass is bounded by scale/radius. -/
theorem poisson_tail_bound {a r:ℝ} (ha:0<a) (hr:0<r) :
    (∫ y in (Icc (-r) r)ᶜ,poissonKernel a y) ≤ 2*a/(Real.pi*r) := by
  have hset : MeasurableSet (Icc (-r) r) := measurableSet_Icc
  rw [setIntegral_compl hset (poisson_integrable ha),poisson_mass ha,
    integral_poisson_Icc ha (by linarith),neg_div,Real.arctan_neg]
  have hInv : (r/a)⁻¹=a/r := by field_simp [ha.ne',hr.ne']
  have hAt := Real.arctan_inv_of_pos (div_pos hr ha)
  rw [hInv] at hAt
  have hle := Real.arctan_le_self (div_nonneg ha.le hr.le)
  have H : 1-(Real.arctan (r/a)- -Real.arctan (r/a))/Real.pi =
      2*Real.arctan (a/r)/Real.pi := by
    field_simp [Real.pi_ne_zero]
    linarith [hAt]
  rw [H]
  have hm := mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ)≤2)
  have hd := div_le_div_of_nonneg_right hm Real.pi_pos.le
  convert hd using 1 <;> ring

/-- Boundary-overlap loss for one Poisson kernel is at most 2√a. -/
theorem poisson_minabs_bound {a:ℝ} (ha:0<a) (ha1:a≤1) :
    (∫ t:ℝ,min 1 |t| *poissonKernel a t) ≤ 2*Real.sqrt a := by
  let r:=Real.sqrt a
  have hr:0<r:=Real.sqrt_pos.2 ha
  have hr2:r^2=a:=Real.sq_sqrt ha.le
  let B:=Icc (-r) r
  have hB:MeasurableSet B:=measurableSet_Icc
  have hi : Integrable (fun t:ℝ=>min 1 |t| *poissonKernel a t) := by
    apply (poisson_integrable ha).bdd_mul (c:=1) (continuous_const.min continuous_abs).aestronglyMeasurable
    exact Eventually.of_forall fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _
  have hmajI : Integrable (fun t:ℝ=>r*poissonKernel a t+(Bᶜ.indicator (poissonKernel a)) t) :=
    ((poisson_integrable ha).const_mul r).add ((poisson_integrable ha).indicator hB.compl)
  have hm := integral_mono hi hmajI (fun t=>by
    by_cases ht:t∈B
    · have ht' : |t|≤r:=abs_le.2 ht
      rw [Set.indicator_of_notMem (show t∉Bᶜ from by simpa using ht),add_zero]
      exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ht') (pk_nonneg ha t)
    · rw [Set.indicator_of_mem (show t∈Bᶜ from ht)]
      have h1:=mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) |t|) (pk_nonneg ha t)
      have h2:=mul_nonneg hr.le (pk_nonneg ha t)
      linarith)
  rw [integral_add ((poisson_integrable ha).const_mul r) ((poisson_integrable ha).indicator hB.compl),
    integral_const_mul,poisson_mass ha,mul_one,integral_indicator hB.compl] at hm
  have htail := poisson_tail_bound ha hr
  have hpi : (2:ℝ)≤Real.pi := (by norm_num : (2:ℝ)≤3).trans Real.pi_gt_three.le
  have h2 : 2*a/(Real.pi*r)≤r := by
    apply (div_le_iff₀ (mul_pos Real.pi_pos hr)).2
    rw [←hr2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (sq_nonneg r)]
  change _ ≤ 2*r
  linarith

end Erdos1968Tail
