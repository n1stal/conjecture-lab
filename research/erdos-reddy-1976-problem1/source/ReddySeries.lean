module
public import ReddyBase
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section
noncomputable section
namespace ErdosReddy1976
open Filter Finset
open scoped BigOperators Topology ENNReal NNReal

private theorem coeff_mul_pow_le_one {a : ℕ → ℝ} (ha : PositiveCoeffs a)
    {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) (hrk : r ≤ k) :
    a k * r^k ≤ 1 := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  calc
    a k * r^k ≤ ((k:ℝ)^k)⁻¹ * r^k :=
      mul_le_mul_of_nonneg_right ((ha.2 k).2 hk) (pow_nonneg hr k)
    _ ≤ ((k:ℝ)^k)⁻¹ * (k:ℝ)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrk k) (by positivity)
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero k (ne_of_gt hkR))

private theorem formal_radius_top {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {a : ℕ → ℝ} (ha : PositiveCoeffs a) (c : ℕ → 𝕜)
    (hc : ∀ k, ‖c k‖ = a k) :
    (FormalMultilinearSeries.ofScalars 𝕜 c).radius = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨N,hN⟩ := exists_nat_gt (r:ℝ)
  apply (FormalMultilinearSeries.ofScalars 𝕜 c).le_radius_of_eventually_le 1
  filter_upwards [eventually_ge_atTop (N+1)] with k hk
  rw [FormalMultilinearSeries.ofScalars_norm, hc k]
  have hn : N ≤ k := by omega
  exact coeff_mul_pow_le_one ha (by omega) r.coe_nonneg
    (hN.le.trans (by exact_mod_cast hn))

theorem series_radius {a : ℕ → ℝ} (ha : PositiveCoeffs a) :
    (FormalMultilinearSeries.ofScalars ℂ (fun k => (a k:ℂ))).radius = ⊤ := by
  apply formal_radius_top ha
  intro k
  rw [Complex.norm_real, Real.norm_of_nonneg (ha.2 k).1.le]

theorem realSeries_radius {a : ℕ → ℝ} (ha : PositiveCoeffs a) :
    (FormalMultilinearSeries.ofScalars ℝ a).radius = ⊤ := by
  apply formal_radius_top ha
  intro k
  exact Real.norm_of_nonneg (ha.2 k).1.le

theorem series_summable {a : ℕ → ℝ} (ha : PositiveCoeffs a) (z : ℂ) :
    Summable (fun k : ℕ => (a k:ℂ)*z^k) := by
  have hz : z ∈ Metric.eball (0:ℂ)
      (FormalMultilinearSeries.ofScalars ℂ (fun k => (a k:ℂ))).radius := by
    simp [series_radius ha]
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    using (FormalMultilinearSeries.ofScalars ℂ (fun k => (a k:ℂ))).summable hz

theorem realSeries_summable {a : ℕ → ℝ} (ha : PositiveCoeffs a) (x : ℝ) :
    Summable (fun k : ℕ => a k*x^k) := by
  have hx : x ∈ Metric.eball (0:ℝ)
      (FormalMultilinearSeries.ofScalars ℝ a).radius := by
    simp [realSeries_radius ha]
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    using (FormalMultilinearSeries.ofScalars ℝ a).summable hx

theorem series_differentiable {a : ℕ → ℝ} (ha : PositiveCoeffs a) :
    Differentiable ℂ (series a) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => (a k:ℂ))
  have hp : p.radius = ⊤ := series_radius ha
  have hfun : p.sum = series a := by
    ext z
    simp only [p, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, series]
  have hf := p.hasFPowerSeriesOnBall (show 0 < p.radius by simp [hp])
  rw [← hfun]
  intro z
  exact (hf.analyticAt_of_mem (show z ∈ Metric.eball (0:ℂ) p.radius by
    simp [hp])).differentiableAt

theorem series_real (a : ℕ → ℝ) (x : ℝ) :
    series a (x:ℂ) = (realSeries a x:ℂ) := by
  unfold series realSeries
  rw [Complex.ofReal_tsum]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]

theorem realSeries_mono {a : ℕ → ℝ} (ha : PositiveCoeffs a) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : realSeries a x ≤ realSeries a y :=
  (realSeries_summable ha x).tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy k) (ha.2 k).1.le)
    (realSeries_summable ha y)

theorem partialValue_ge_one {a : ℕ → ℝ} (ha : PositiveCoeffs a) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) : 1 ≤ partialValue a n x := by
  have h : a 0*x^0 ≤ ∑ k ∈ Finset.range (n+1), a k*x^k :=
    Finset.single_le_sum (f := fun k : ℕ => a k*x^k)
      (fun k _ => mul_nonneg (ha.2 k).1.le (pow_nonneg hx k)) (by simp)
  simpa [partialValue, ha.1] using h

theorem partialValue_mono_n {a : ℕ → ℝ} (ha : PositiveCoeffs a) {d n : ℕ}
    {x : ℝ} (hx : 0 ≤ x) (hdn : d ≤ n) : partialValue a d x ≤ partialValue a n x := by
  unfold partialValue
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hdn))
    (fun k _ _ => mul_nonneg (ha.2 k).1.le (pow_nonneg hx k))

theorem partialValue_mono_x {a : ℕ → ℝ} (ha : PositiveCoeffs a) {n : ℕ}
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : partialValue a n x ≤ partialValue a n y := by
  unfold partialValue
  exact Finset.sum_le_sum (fun k _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy k) (ha.2 k).1.le)

theorem partialValue_le_realSeries {a : ℕ → ℝ} (ha : PositiveCoeffs a) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) : partialValue a n x ≤ realSeries a x :=
  (realSeries_summable ha x).sum_le_tsum (Finset.range (n+1))
    (fun k _ => mul_nonneg (ha.2 k).1.le (pow_nonneg hx k))

theorem realSeries_ge_one {a : ℕ → ℝ} (ha : PositiveCoeffs a) {x : ℝ}
    (hx : 0 ≤ x) : 1 ≤ realSeries a x :=
  (partialValue_ge_one ha 0 hx).trans (partialValue_le_realSeries ha 0 hx)

theorem realSeries_sub_partialValue {a : ℕ → ℝ} (ha : PositiveCoeffs a)
    (n : ℕ) (x : ℝ) :
    realSeries a x - partialValue a n x =
      ∑' k : ℕ, a (k+(n+1))*x^(k+(n+1)) := by
  have h := (realSeries_summable ha x).sum_add_tsum_nat_add (n+1)
  change partialValue a n x + (∑' k : ℕ, a (k+(n+1))*x^(k+(n+1))) =
    realSeries a x at h
  linarith

theorem realSeries_tail_mono {a : ℕ → ℝ} (ha : PositiveCoeffs a)
    (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    realSeries a x - partialValue a n x ≤ realSeries a y - partialValue a n y := by
  rw [realSeries_sub_partialValue ha n x, realSeries_sub_partialValue ha n y]
  have hsx : Summable (fun k : ℕ => a (k+(n+1))*x^(k+(n+1))) :=
    (summable_nat_add_iff (n+1)).2 (realSeries_summable ha x)
  have hsy : Summable (fun k : ℕ => a (k+(n+1))*y^(k+(n+1))) :=
    (summable_nat_add_iff (n+1)).2 (realSeries_summable ha y)
  exact hsx.tsum_le_tsum
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (ha.2 _).1.le) hsy

theorem series_norm_le_realSeries {a : ℕ → ℝ} (ha : PositiveCoeffs a) (z : ℂ) :
    ‖series a z‖ ≤ realSeries a ‖z‖ := by
  have heq : ∀ k : ℕ, ‖(a k:ℂ)*z^k‖ = a k * ‖z‖^k := fun k => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ha.2 k).1.le]
  have hs : Summable (fun k : ℕ => ‖(a k:ℂ)*z^k‖) := by
    simp_rw [heq]
    exact realSeries_summable ha ‖z‖
  calc
    ‖series a z‖ ≤ ∑' k : ℕ, ‖(a k:ℂ)*z^k‖ := norm_tsum_le_tsum_norm hs
    _ = realSeries a ‖z‖ := tsum_congr heq

theorem maxModulus_eq_realSeries {a : ℕ → ℝ} (ha : PositiveCoeffs a)
    {r : ℝ} (hr : 0 ≤ r) : maxModulus a r = realSeries a r := by
  let S : Set ℝ := {u : ℝ | ∃ z : ℂ, ‖z‖=r ∧ u=‖series a z‖}
  have hmem : realSeries a r ∈ S := by
    refine ⟨(r:ℂ), ?_, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg hr]
    · rw [series_real, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans (realSeries_ge_one ha hr))]
  have hub : ∀ u ∈ S, u ≤ realSeries a r := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := hu
    simpa only [hz] using series_norm_le_realSeries ha z
  change sSup S = realSeries a r
  exact le_antisymm (csSup_le ⟨_,hmem⟩ hub) (le_csSup ⟨_,hub⟩ hmem)

end ErdosReddy1976
