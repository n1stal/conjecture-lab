module
public import GHRAAllPotential
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
namespace GHRAOne
open Set Filter MeasureTheory Real intervalIntegral
open scoped Classical Topology Interval

/-- Literal Euclidean closed disk and its boundary circle. -/
def entropyDisk (r : ℝ) : Set ℂ := Metric.closedBall (0:ℂ) r
def entropyCircle (r : ℝ) : Set ℂ := Metric.sphere (0:ℂ) r

theorem mem_entropyDisk_iff {r:ℝ} {z:ℂ} : z ∈ entropyDisk r ↔ ‖z‖≤r := by
  simp [entropyDisk,Metric.mem_closedBall,dist_zero_right]

theorem mem_entropyCircle_iff {r:ℝ} {z:ℂ} : z ∈ entropyCircle r ↔ ‖z‖=r := by
  simp [entropyCircle,Metric.mem_sphere,dist_zero_right]

theorem entropyDisk_compact (r:ℝ) : IsCompact (entropyDisk r) :=
  isCompact_closedBall _ _

theorem entropyDisk_nonempty {r:ℝ} (hr:0≤r) : (entropyDisk r).Nonempty :=
  ⟨0,mem_entropyDisk_iff.mpr (by simpa using hr)⟩

theorem entropyCircle_compact (r:ℝ) : IsCompact (entropyCircle r) :=
  isCompact_sphere _ _

theorem entropyCircle_nonempty {r:ℝ} (hr:0≤r) : (entropyCircle r).Nonempty := by
  refine ⟨(r:ℂ),mem_entropyCircle_iff.mpr ?_⟩
  simp [Real.norm_eq_abs,abs_of_nonneg hr]

theorem entropyCircle_subset_disk (r:ℝ) : entropyCircle r ⊆ entropyDisk r :=
  fun _ hz => mem_entropyDisk_iff.mpr (mem_entropyCircle_iff.mp hz).le

/-- The scalar logarithmic constant of the pinned-charge test law.
`Real.log 0 = 0` here implements the continuous scalar value `0 log 0=0`;
no such convention is used for a singular pair potential. -/
def entropyConstant (β:ℝ) : ℝ :=
  ((1+β)*Real.log (1+β)+(1-β)*Real.log (1-β))/2

theorem entropyConstant_zero : entropyConstant 0 = 0 := by simp [entropyConstant]

theorem entropyConstant_one : entropyConstant 1 = Real.log 2 := by
  unfold entropyConstant
  norm_num <;> ring

theorem continuous_entropyConstant : Continuous entropyConstant := by
  unfold entropyConstant
  exact (((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).div_const 2)

theorem hasDerivAt_entropyConstant {β:ℝ} (hβ0:0<β) (hβ1:β<1) :
    HasDerivAt entropyConstant ((Real.log (1+β)-Real.log (1-β))/2) β := by
  have h1 : 1+β≠0 := by linarith
  have h2 : 1-β≠0 := by linarith
  have hplus := (Real.hasDerivAt_mul_log h1).comp β ((hasDerivAt_const β (1:ℝ)).add (hasDerivAt_id β))
  have hminus := (Real.hasDerivAt_mul_log h2).comp β ((hasDerivAt_const β (1:ℝ)).sub (hasDerivAt_id β))
  have h := (hplus.add hminus).div_const 2
  convert h using 1 <;> first | rfl | ring

theorem entropyConstant_strictMono : StrictMonoOn entropyConstant (Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_entropyConstant.continuousOn
  intro β hβ
  rw [interior_Icc] at hβ
  rw [(hasDerivAt_entropyConstant hβ.1 hβ.2).deriv]
  have hh := Real.log_lt_log (sub_pos.mpr hβ.2) (show 1-β<1+β by linarith [hβ.1])
  linarith

theorem entropyConstant_pos {β:ℝ} (hβ0:0<β) (hβ1:β≤1) : 0<entropyConstant β := by
  have h := entropyConstant_strictMono (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,by norm_num⟩)
    (show β∈Icc 0 1 from ⟨hβ0.le,hβ1⟩) hβ0
  rwa [entropyConstant_zero] at h

theorem entropyConstant_lt_log_two {β:ℝ} (hβ0:0≤β) (hβ1:β<1) :
    entropyConstant β < Real.log 2 := by
  have h := entropyConstant_strictMono (show β∈Icc 0 1 from ⟨hβ0,hβ1.le⟩)
    (show (1:ℝ)∈Icc 0 1 from ⟨by norm_num,le_rfl⟩) hβ1
  rwa [entropyConstant_one] at h

theorem entropyConstant_root {r:ℝ} (hr0:1/2<r) (hr1:r<1) :
    ∃ β:ℝ, 0<β ∧ β<1 ∧ Real.log r+entropyConstant β=0 := by
  have hr:0<r := by linarith
  have hneg := Real.log_neg (by linarith : 0<r) hr1
  have hpos : 0 < -Real.log r := neg_pos.mpr hneg
  have hupper : -Real.log r < Real.log 2 := by
    have h := Real.log_lt_log (show (0:ℝ)<1/2 by norm_num) hr0
    rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (2:ℝ)≠0),Real.log_one,zero_sub] at h
    linarith
  have ht : -Real.log r ∈ Icc (entropyConstant 0) (entropyConstant 1) := by
    rw [entropyConstant_zero,entropyConstant_one]
    exact ⟨hpos.le,hupper.le⟩
  obtain ⟨β,hβ,hval⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1)
    continuous_entropyConstant.continuousOn ht
  have hβ0 : 0<β := by
    by_contra! h
    have he : β=0 := le_antisymm h hβ.1
    rw [he,entropyConstant_zero] at hval
    linarith
  have hβ1 : β<1 := by
    by_contra! h
    have he : β=1 := le_antisymm hβ.2 h
    rw [he,entropyConstant_one] at hval
    linarith
  exact ⟨β,hβ0,hβ1,by linarith⟩

/-- The exact fraction, written as the uniquely determined root of the
binary-entropy equation on the interior radius range. -/
def entropyRoot (r:ℝ) : ℝ :=
  if h : 1/2<r ∧ r<1 then Classical.choose (entropyConstant_root h.1 h.2) else 0

def diskEntropyFraction (r:ℝ) : ℝ :=
  if r≤1/2 then 0 else if 1≤r then 1 else 1-entropyRoot r

theorem diskEntropyFraction_small {r:ℝ} (hr:r≤1/2) : diskEntropyFraction r=0 := by
  unfold diskEntropyFraction
  rw [if_pos hr]

theorem diskEntropyFraction_large {r:ℝ} (hr:1≤r) : diskEntropyFraction r=1 := by
  have h : ¬ r≤1/2 := by linarith
  unfold diskEntropyFraction
  rw [if_neg h,if_pos hr]

theorem diskEntropyFraction_interior {r:ℝ} (hr0:1/2<r) (hr1:r<1) :
    ∃ β:ℝ, 0<β ∧ β<1 ∧ Real.log r+entropyConstant β=0 ∧ diskEntropyFraction r=1-β := by
  let h : 1/2<r ∧ r<1 := ⟨hr0,hr1⟩
  obtain ⟨hβ0,hβ1,he⟩ := Classical.choose_spec (entropyConstant_root h.1 h.2)
  refine ⟨Classical.choose (entropyConstant_root h.1 h.2),hβ0,hβ1,he,?_⟩
  unfold diskEntropyFraction entropyRoot
  rw [if_neg (not_le_of_gt hr0),if_neg (not_le_of_gt hr1),dif_pos h]

/-- Endpoint-integrable scalar identity used to evaluate the exact test
potential at its central antipodal point. -/
theorem entropyConstant_eq_integral {β:ℝ} (hβ0:0<β) (hβ1:β<1) :
    Real.log 2 + (∫ u in Set.Ioo β 1, ((Real.log (1-u)-Real.log (1+u))/2) ∂volume) =
      entropyConstant β := by
  have hm : IntervalIntegrable (fun u:ℝ=>Real.log (1-u)) volume β 1 := by
    have h : IntervalIntegrable Real.log volume (0:ℝ) (1-β) := intervalIntegrable_log'
    convert (h.comp_sub_left 1).symm using 1 <;> ring
  have hp : IntervalIntegrable (fun u:ℝ=>Real.log (1+u)) volume β 1 := by
    have h : IntervalIntegrable Real.log volume (1+β) (1+1) := intervalIntegrable_log'
    convert h.comp_add_left 1 using 1 <;> ring
  have hshiftm : (∫ u in β..1, Real.log (1-u)) =
      (1-β)*Real.log (1-β)-(1-β) := by
    rw [intervalIntegral.integral_comp_sub_left Real.log 1,sub_self,integral_log]
    ring
  have hshiftp : (∫ u in β..1, Real.log (1+u)) =
      2*Real.log 2-(1+β)*Real.log (1+β)-2+(1+β) := by
    rw [intervalIntegral.integral_comp_add_left Real.log 1,integral_log]
    norm_num
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hβ1.le,
    intervalIntegral.integral_div,intervalIntegral.integral_sub hm hp,hshiftm,hshiftp]
  unfold entropyConstant
  ring

end GHRAOne
