module
public import GHRAAllPotential
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Sequences

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Metric Complex Real Bornology
open scoped Topology Classical ENNReal Interval

variable {K : Set ℂ}

/-- True ambient kernels, retaining the singularity by finite truncation. -/
def ambientLogKernel (x : ℂ) (y : K) : ℝ := Real.log (dist x (y:ℂ))
def ambientTruncKernel (R : ℕ) (x : ℂ) (y : K) : ℝ :=
  Real.log (max (dist x (y:ℂ)) (Real.exp (-(R:ℝ))))
def ambientTruncPotential (μ : Measure K) (R : ℕ) (x : ℂ) : ℝ :=
  ∫ y,ambientTruncKernel R x y ∂μ
def ambientExtendedPotential (μ : Measure K) (x : ℂ) : EReal :=
  ⨅ R : ℕ, (ambientTruncPotential μ R x : EReal)
def ambientLogPotential (μ : Measure K) (x : ℂ) : ℝ :=
  ∫ y,ambientLogKernel x y ∂μ

theorem ambientLogKernel_coe (x y : K) :
    ambientLogKernel (x:ℂ) y = logKernel x y := rfl
theorem ambientTruncKernel_coe (R : ℕ) (x y : K) :
    ambientTruncKernel R (x:ℂ) y = truncKernel R x y := rfl
theorem ambientTruncPotential_coe (μ : Measure K) (R : ℕ) (x : K) :
    ambientTruncPotential μ R (x:ℂ) = truncPotential μ R x := rfl
theorem ambientLogPotential_coe (μ : Measure K) (x : K) :
    ambientLogPotential μ (x:ℂ) = logPotential μ x := rfl
theorem ambientExtendedPotential_coe (μ : Measure K) (x : K) :
    ambientExtendedPotential μ (x:ℂ) = extendedLogPotential μ x := rfl

theorem continuous_ambientTruncKernel (R : ℕ) :
    Continuous (fun p : ℂ × K => ambientTruncKernel R p.1 p.2) := by
  apply Real.continuousOn_log.comp_continuous
    ((continuous_fst.dist (continuous_subtype_val.comp continuous_snd)).max continuous_const)
  intro xy
  exact ne_of_gt ((Real.exp_pos _).trans_le (le_max_right _ _))

theorem continuous_ambientTruncKernel_row (R : ℕ) (x : ℂ) :
    Continuous (ambientTruncKernel (K:=K) R x) :=
  (continuous_ambientTruncKernel R).comp (continuous_const.prodMk continuous_id)

theorem continuous_ambientTruncKernel_anchor (R : ℕ) (y : K) :
    Continuous (fun x : ℂ => ambientTruncKernel R x y) :=
  (continuous_ambientTruncKernel R).comp (continuous_id.prodMk continuous_const)

theorem integrable_ambientTruncKernel_row (hK : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] (R : ℕ) (x : ℂ) :
    Integrable (ambientTruncKernel R x) μ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (continuous_ambientTruncKernel_row R x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem ambientTruncKernel_lower (R : ℕ) (x : ℂ) (y : K) :
    -(R:ℝ) ≤ ambientTruncKernel R x y := by
  rw [←Real.log_exp (-(R:ℝ))]
  exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)

private theorem ambientTruncKernel_norm_bound (R : ℕ) (x : ℂ) (y : K)
    (B : ℝ) (hB : ‖x‖ + ‖(y:ℂ)‖ ≤ B) :
    ‖ambientTruncKernel R x y‖ ≤ (R:ℝ)+Real.log (max 1 B) := by
  have he : Real.exp (-(R:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hD : dist x (y:ℂ) ≤ B := (dist_le_norm_add_norm _ _).trans hB
  have hu : ambientTruncKernel R x y ≤ Real.log (max 1 B) :=
    Real.log_le_log ((Real.exp_pos _).trans_le (le_max_right _ _))
      (max_le (hD.trans (le_max_right _ _)) (he.trans (le_max_left _ _)))
  have hl := ambientTruncKernel_lower R x y
  have hh : 0 ≤ Real.log (max 1 B) := Real.log_nonneg (le_max_left _ _)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) R]

theorem continuous_ambientTruncPotential (hK : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] (R : ℕ) : Continuous (ambientTruncPotential μ R) := by
  apply continuous_iff_seqContinuous.2
  intro u x hu
  change Tendsto (fun n=>ambientTruncPotential μ R (u n)) atTop
    (𝓝 (ambientTruncPotential μ R x))
  obtain ⟨B,hB⟩ := (Metric.isBounded_range_of_tendsto u hu).exists_norm_le
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  unfold ambientTruncPotential
  apply tendsto_integral_of_dominated_convergence (fun _ : K=>(R:ℝ)+Real.log (max 1 (B+C)))
  · exact fun n=>(continuous_ambientTruncKernel_row R (u n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun y=>ambientTruncKernel_norm_bound R (u n) y (B+C)
      (add_le_add (hB _ (Set.mem_range_self n)) (hC _ y.property))
  · exact Eventually.of_forall fun y=>(continuous_ambientTruncKernel_anchor R y).continuousAt.tendsto.comp hu

theorem ambientTruncPotential_antitone (hK : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] (x : ℂ) : Antitone (fun R : ℕ=>ambientTruncPotential μ R x) := by
  intro R S hRS
  apply integral_mono (integrable_ambientTruncKernel_row hK μ S x)
    (integrable_ambientTruncKernel_row hK μ R x)
  intro y
  unfold ambientTruncKernel
  apply Real.log_le_log ((Real.exp_pos _).trans_le (le_max_right _ _))
  apply max_le_max le_rfl
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (by exact_mod_cast hRS)

/-- Outside the truncated neighborhood of the support, all later truncations
agree exactly, so the genuine extended potential is this finite potential. -/
theorem ambientExtendedPotential_eq_trunc_of_separated (hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] (R : ℕ) (x : ℂ)
    (hsep : ∀ᵐ y : K ∂μ, Real.exp (-(R:ℝ)) ≤ dist x (y:ℂ)) :
    ambientExtendedPotential μ x = (ambientTruncPotential μ R x : EReal) := by
  have he (S : ℕ) (hRS : R≤S) :
      ambientTruncPotential μ S x = ambientTruncPotential μ R x := by
    unfold ambientTruncPotential
    apply integral_congr_ae
    filter_upwards [hsep] with y hy
    have hs : Real.exp (-(S:ℝ)) ≤ Real.exp (-(R:ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (by exact_mod_cast hRS)
    simp only [ambientTruncKernel,max_eq_left hy,max_eq_left (hs.trans hy)]
  unfold ambientExtendedPotential
  apply le_antisymm
  · exact iInf_le (fun S : ℕ=>(ambientTruncPotential μ S x:EReal)) R
  · apply le_iInf
    intro S
    by_cases hRS:R≤S
    · rw [he S hRS]
    · exact EReal.coe_le_coe_iff.mpr (ambientTruncPotential_antitone hK μ x (le_of_not_ge hRS))

/-- Exact Jensen mean of the ordinary logarithm on a nondegenerate circle.
This mean is integrable even when the pole lies on the circle. -/
theorem log_circleAverage_max (a c : ℂ) {r : ℝ} (hr : 0<r) :
    Real.circleAverage (fun z : ℂ=>Real.log (dist z a)) c r =
      Real.log (max (dist c a) r) := by
  simp only [dist_eq_norm]
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne',
    Real.posLog_eq_log_max_one (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _)),
    ←Real.log_mul hr.ne' (ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))]
  congr 1
  rw [mul_max_of_nonneg _ _ hr.le,mul_one,←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul,max_comm]

/-- The actual truncation is sub-mean on every nondegenerate circle.
The ordinary Real.log value at coincidence is explicitly replaced before
comparing means; a singleton does not change a circle integral. -/
theorem ambientTruncKernel_circle_submean (R : ℕ) (c : ℂ) (y : K)
    {r : ℝ} (hr : 0<r) :
    ambientTruncKernel R c y ≤
      Real.circleAverage (fun z=>ambientTruncKernel R z y) c r := by
  classical
  let f : ℂ→ℝ := fun z=>ambientTruncKernel R z y
  have hfi : CircleIntegrable f c r :=
    (continuous_ambientTruncKernel_anchor R y).continuousOn.circleIntegrable'
  have hlow : -(R:ℝ) ≤ Real.circleAverage f c r := by
    rw [←Real.circleAverage_const (-(R:ℝ)) c r]
    exact Real.circleAverage_mono (circleIntegrable_const _ _ _) hfi
      (fun z _=>ambientTruncKernel_lower R z y)
  let g : ℂ→ℝ := fun z=>if z=(y:ℂ) then f z else Real.log (dist z (y:ℂ))
  have he : (fun z : ℂ=>Real.log (dist z (y:ℂ))) =ᶠ[codiscreteWithin (sphere c |r|)] g := by
    filter_upwards [compl_singleton_mem_codiscreteWithin (s:=sphere c |r|) (y:ℂ)] with z hz
    have hz' : z≠(y:ℂ) := hz
    simp [g,hz']
  have hgi : CircleIntegrable g c r :=
    CircleIntegrable.congr_codiscreteWithin he (by
      simpa only [dist_eq_norm] using
        (circleIntegrable_log_norm_sub_const (a:=(y:ℂ)) (c:=c) r))
  have hlog : Real.log (max (dist c (y:ℂ)) r) ≤ Real.circleAverage f c r := by
    rw [←log_circleAverage_max (y:ℂ) c hr,Real.circleAverage_congr_codiscreteWithin he hr.ne']
    apply Real.circleAverage_mono hgi hfi
    intro z _
    by_cases hz:z=(y:ℂ)
    · simp [g,hz]
    · simp only [g,hz,if_false,f,ambientTruncKernel]
      exact Real.log_le_log (dist_pos.mpr hz) (le_max_left _ _)
  by_cases h : dist c (y:ℂ) ≤ Real.exp (-(R:ℝ))
  · simpa only [ambientTruncKernel,max_eq_right h,Real.log_exp,f] using hlow
  · have h' : Real.exp (-(R:ℝ)) ≤ dist c (y:ℂ) := le_of_not_ge h
    unfold ambientTruncKernel
    rw [max_eq_left h']
    exact (Real.log_le_log ((Real.exp_pos _).trans_le h') (le_max_left _ _)).trans hlog

/-- Fubini for the literal bounded continuous truncated kernel. Angle
integration is over the actual interval [0,2*pi], not a discretized law. -/
theorem ambientTruncPotential_circleAverage (hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] (R : ℕ) (c : ℂ) (r : ℝ) :
    Real.circleAverage (ambientTruncPotential μ R) c r =
      ∫ y,Real.circleAverage (fun z=>ambientTruncKernel R z y) c r ∂μ := by
  let F : ℝ × K→ℝ := fun p=>ambientTruncKernel R (circleMap c r p.1) p.2
  have hF : Continuous F := (continuous_ambientTruncKernel R).comp
    (((continuous_circleMap c r).comp continuous_fst).prodMk continuous_snd)
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  have hbound (θ : ℝ) : ‖circleMap c r θ‖ ≤ ‖c‖+|r| := by
    simpa [add_comm] using norm_circleMap_sub_le c r θ (0:ℂ)
  letI : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) (2*π))) :=
    Real.isFiniteMeasure_restrict_Ioc _ _
  have hInt : Integrable F ((volume.restrict (uIoc 0 (2*π))).prod μ) := by
    apply (integrable_const ((R:ℝ)+Real.log (max 1 (‖c‖+|r|+B)))).mono'
      hF.aestronglyMeasurable
    exact Eventually.of_forall fun p=>ambientTruncKernel_norm_bound R (circleMap c r p.1) p.2 _
      (add_le_add (hbound p.1) (hB _ p.2.property))
  have hswap :
      (∫ θ in 0..2*π,∫ y,ambientTruncKernel R (circleMap c r θ) y ∂μ) =
      ∫ y,(∫ θ in 0..2*π,ambientTruncKernel R (circleMap c r θ) y) ∂μ :=
    intervalIntegral_integral_swap hInt
  simp only [Real.circleAverage_def,smul_eq_mul,ambientTruncPotential]
  rw [hswap,integral_const_mul]

/-- The full ambient truncated potential inherits the circle sub-mean
property by ordinary bounded Fubini. -/
theorem ambientTruncPotential_submean (hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] (R : ℕ) (c : ℂ)
    {r : ℝ} (hr : 0<r) :
    ambientTruncPotential μ R c ≤ Real.circleAverage (ambientTruncPotential μ R) c r := by
  rw [ambientTruncPotential_circleAverage hK μ R c r]
  unfold ambientTruncPotential
  have hMean : Integrable (fun y : K=>Real.circleAverage
      (fun z=>ambientTruncKernel R z y) c r) μ := by
    let F : ℝ × K→ℝ := fun p=>ambientTruncKernel R (circleMap c r p.1) p.2
    have hF : Continuous F := (continuous_ambientTruncKernel R).comp
      (((continuous_circleMap c r).comp continuous_fst).prodMk continuous_snd)
    obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
    letI : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) (2*π))) :=
      Real.isFiniteMeasure_restrict_Ioc _ _
    have hInt : Integrable F ((volume.restrict (uIoc 0 (2*π))).prod μ) := by
      apply (integrable_const ((R:ℝ)+Real.log (max 1 (‖c‖+|r|+B)))).mono'
        hF.aestronglyMeasurable
      apply Eventually.of_forall
      intro p
      have hbound : ‖circleMap c r p.1‖ ≤ ‖c‖+|r| := by
        simpa [add_comm] using norm_circleMap_sub_le c r p.1 (0:ℂ)
      exact ambientTruncKernel_norm_bound R (circleMap c r p.1) p.2 _
        (add_le_add hbound (hB _ p.2.property))
    have h := hInt.integral_prod_right
    simp only [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simpa only [uIoc_of_le Real.two_pi_pos.le] using h.const_mul ((2*π)⁻¹)
  exact integral_mono (integrable_ambientTruncKernel_row hK μ R c) hMean
    (fun y=>ambientTruncKernel_circle_submean R c y hr)

/-- On a circle and its center separated from a full-measure set of roots
by at least exp(-R), and radius at most that bound, the mean is exact. -/
theorem ambientTruncPotential_circle_eq_of_separated (hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] (A : Set K)
    (hA : ∀ᵐ y ∂μ,y∈A) (R : ℕ) (c : ℂ) {r : ℝ}
    (hr : 0<r) (hrR : r ≤ Real.exp (-(R:ℝ)))
    (hsep : ∀ z∈closedBall c r,∀ y∈A,Real.exp (-(R:ℝ)) ≤ dist z (y:ℂ)) :
    Real.circleAverage (ambientTruncPotential μ R) c r = ambientTruncPotential μ R c := by
  rw [ambientTruncPotential_circleAverage hK μ R c r]
  unfold ambientTruncPotential
  apply integral_congr_ae
  filter_upwards [hA] with y hy
  have hc := hsep c (mem_closedBall_self hr.le) y hy
  have hEq : Real.circleAverage (fun z=>ambientTruncKernel R z y) c r =
      Real.circleAverage (fun z : ℂ=>Real.log (dist z (y:ℂ))) c r := by
    apply Real.circleAverage_congr_sphere
    intro z hz
    rw [abs_of_pos hr] at hz
    simp only [ambientTruncKernel,max_eq_left (hsep z (sphere_subset_closedBall hz) y hy)]
  rw [hEq,log_circleAverage_max (y:ℂ) c hr,max_eq_left (hrR.trans hc)]
  simp only [ambientTruncKernel,max_eq_left hc]

end GHRAOne
