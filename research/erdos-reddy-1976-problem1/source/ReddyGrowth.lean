module
public import ReddyTail
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
noncomputable section
namespace ErdosReddy1976
open Filter Finset
open scoped BigOperators Topology

/-- Actual positive-axis values, and hence actual maximum moduli, have
order at most one by coefficient comparison with the exponential. -/
theorem realSeries_le_exp {r:ℝ} (hr:0≤r) :
    realSeries coefficient r≤Real.exp r := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp r)
  rw [← Real.exp_eq_exp_ℝ] at hs
  calc
    _ ≤ ∑' k:ℕ, r^k/(Nat.factorial k:ℝ) := by
      apply (realSeries_summable coefficient_positiveCoeffs r).tsum_le_tsum _ hs.summable
      intro k
      cases k with
      | zero => simp [coefficient_zero]
      | succ k =>
        have h := (coefficient_positiveCoeffs.2 (k+1)).2 (by omega)
        have hf : (Nat.factorial (k+1):ℝ)≤((k+1:ℕ):ℝ)^(k+1) := by
          exact_mod_cast Nat.factorial_le_pow (k+1)
        have hpos : (0:ℝ)<(Nat.factorial (k+1):ℝ) := by
          exact_mod_cast Nat.factorial_pos (k+1)
        have hb : coefficient (k+1)≤(Nat.factorial (k+1):ℝ)⁻¹ :=
          h.trans (inv_anti₀ hpos hf)
        rw [div_eq_mul_inv,mul_comm]
        exact mul_le_mul_of_nonneg_left hb (pow_nonneg hr _)
    _ = _ := hs.tsum_eq

theorem realSeries_ge_linear {r:ℝ} (hr:0≤r) : r≤realSeries coefficient r := by
  calc
    r=coefficient 1*r^1 := by simp [coefficient_one]
    _ ≤ partialValue coefficient 1 r := partialValue_ge_term le_rfl hr
    _ ≤ _ := partialValue_le_realSeries coefficient_positiveCoeffs 1 hr

def growthOrderRatio (r:ℝ) : ℝ :=
  Real.log (Real.log (maxModulus coefficient r)) / Real.log r

theorem growthOrderRatio_eventual_bounds :
    ∀ᶠ r:ℝ in atTop, 0≤growthOrderRatio r ∧ growthOrderRatio r≤1 := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with r hr
  have hr1 : 1<r := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hr
  have hr0 : 0<r := zero_lt_one.trans hr1
  have hlog := Real.log_pos hr1
  have hge := realSeries_ge_linear hr0.le
  have hle := realSeries_le_exp hr0.le
  have hlogg : 0<Real.log (realSeries coefficient r) := Real.log_pos (hr1.trans_le hge)
  have hlog1 : 1≤Real.log (realSeries coefficient r) := by
    calc
      1=Real.log (Real.exp 1) := by rw [Real.log_exp]
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (hr.trans hge)
  have hlogr : Real.log (realSeries coefficient r)≤r := by
    calc
      _ ≤ Real.log (Real.exp r) := Real.log_le_log (hr0.trans_le hge) hle
      _ = r := Real.log_exp r
  unfold growthOrderRatio
  rw [maxModulus_eq_realSeries coefficient_positiveCoeffs hr0.le]
  exact ⟨div_nonneg (Real.log_nonneg hlog1) hlog.le,
    (div_le_one hlog).2 (Real.log_le_log hlogg hlogr)⟩

theorem cutoff_growth_lower (j:ℕ) :
    (2:ℝ)^(cutoff j)≤maxModulus coefficient (2*(cutoff j:ℝ)) := by
  have hd : (0:ℝ)<(cutoff j:ℝ) := by exact_mod_cast cutoff_pos j
  rw [maxModulus_eq_realSeries coefficient_positiveCoeffs (by positivity)]
  calc
    _ = coefficient (cutoff j)*(2*(cutoff j:ℝ))^(cutoff j) := by
      rw [coefficient_cutoff,mul_pow]
      field_simp [hd.ne']
    _ ≤ partialValue coefficient (cutoff j) (2*(cutoff j:ℝ)) :=
      partialValue_ge_term le_rfl (by positivity)
    _ ≤ _ := partialValue_le_realSeries coefficient_positiveCoeffs _ (by positivity)

theorem cutoff_radius_tendsto :
    Tendsto (fun j:ℕ=>2*(cutoff j:ℝ)) atTop atTop := by
  exact (tendsto_natCast_atTop_atTop.comp cutoff_tendsto).const_mul_atTop (by norm_num)

theorem cutoff_order_lower (j:ℕ) :
    1+(Real.log (Real.log 2)-Real.log 2)/Real.log (2*(cutoff j:ℝ))≤
      growthOrderRatio (2*(cutoff j:ℝ)) := by
  have hd1 : (1:ℝ)≤(cutoff j:ℝ) := by exact_mod_cast cutoff_pos j
  have hd : (0:ℝ)<(cutoff j:ℝ) := zero_lt_one.trans_le hd1
  have hrad : 1<2*(cutoff j:ℝ) := by linarith
  have hlog : 0<Real.log (2*(cutoff j:ℝ)) := Real.log_pos hrad
  have hlog2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hM := cutoff_growth_lower j
  have hpos : 0<(2:ℝ)^(cutoff j) := by positivity
  have hlogM := Real.log_le_log hpos hM
  rw [Real.log_pow] at hlogM
  have hcast : 0<(cutoff j:ℝ)*Real.log (2:ℝ) := mul_pos hd hlog2
  have hloglogM := Real.log_le_log hcast hlogM
  unfold growthOrderRatio
  calc
    _ = Real.log ((cutoff j:ℝ)*Real.log 2)/Real.log (2*(cutoff j:ℝ)) := by
      rw [Real.log_mul hd.ne' hlog2.ne',
        Real.log_mul (by norm_num : (2:ℝ)≠0) hd.ne']
      have hne : Real.log 2+Real.log (cutoff j:ℝ)≠0 := by
        rw [← Real.log_mul (by norm_num : (2:ℝ)≠0) hd.ne']
        exact hlog.ne'
      field_simp [hne]; ring
    _ ≤ _ := div_le_div_of_nonneg_right hloglogM hlog.le

theorem cutoff_order_lower_tendsto :
    Tendsto (fun j:ℕ => 1+(Real.log (Real.log 2)-Real.log 2)/
      Real.log (2*(cutoff j:ℝ))) atTop (𝓝 1) := by
  have hlog := Real.tendsto_log_atTop.comp cutoff_radius_tendsto
  have hdiv := hlog.const_div_atTop (Real.log (Real.log 2)-Real.log 2)
  simpa using hdiv.const_add (1:ℝ)

/-- The order is the genuine logarithmic maximum-modulus limsup, not a
coefficient-growth surrogate. -/
theorem exact_growth_order : limsup growthOrderRatio atTop=1 := by
  have hupper : ∀ᶠ r:ℝ in atTop, growthOrderRatio r≤1 :=
    growthOrderRatio_eventual_bounds.mono (fun _ h=>h.2)
  have hlower : ∀ᶠ r:ℝ in atTop, 0≤growthOrderRatio r :=
    growthOrderRatio_eventual_bounds.mono (fun _ h=>h.1)
  apply le_antisymm
  · exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ hlower) hupper
  · apply le_limsup_of_le ⟨1,hupper⟩
    intro b hb
    apply le_of_tendsto cutoff_order_lower_tendsto
    exact (cutoff_radius_tendsto.eventually hb).mono (fun j hj=>(cutoff_order_lower j).trans hj)

end ErdosReddy1976
