module
public import ReddyTail

@[expose] public section
noncomputable section
namespace ErdosReddy1976
open Filter
open scoped Topology ENNReal

theorem rootError_nonneg (g:ℝ→ℝ) (n:ℕ) : 0≤rootError g n :=
  Real.rpow_nonneg ENNReal.toReal_nonneg _

theorem rootError_of_dyadic_bound {n k:ℕ}
    (h : approximationError (realSeries coefficient) n≤
      ENNReal.ofReal (((2:ℝ)^k)⁻¹)) :
    rootError (realSeries coefficient) n ≤ (2:ℝ)^(-((k:ℝ)/(n:ℝ))) := by
  have he : (approximationError (realSeries coefficient) n).toReal≤((2:ℝ)^k)⁻¹ := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (by positivity)] at hh
  unfold rootError
  calc
    _ ≤ (((2:ℝ)^k)⁻¹)^((n:ℝ)⁻¹) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg he (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : 0≤(2:ℝ))]
      rw [← Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
      congr 1
      ring

theorem rootError_eventual_upper :
    ∀ᶠ n:ℕ in atTop,
      rootError (realSeries coefficient) n≤(2:ℝ)^(-(1/128:ℝ)) := by
  filter_upwards [eventually_ge_atTop (128:ℕ)] with n hn
  have hn0 : 0<n := by omega
  have hfloor : n≤128*(n/64) := by omega
  have hR : (n:ℝ)≤128*((n/64:ℕ):ℝ) := by exact_mod_cast hfloor
  have hnR : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn0
  have hratio : (1/128:ℝ)≤((n/64:ℕ):ℝ)/(n:ℝ) :=
    (le_div_iff₀ hnR).2 (by linarith)
  exact (rootError_of_dyadic_bound (all_degree_error hn0)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hratio))

theorem rootError_limsup_lt_one :
    limsup (rootError (realSeries coefficient)) atTop<1 := by
  have hc : (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·)
      (rootError (realSeries coefficient)) :=
    isCoboundedUnder_le_of_le _ (rootError_nonneg _)
  exact (limsup_le_of_le hc rootError_eventual_upper).trans_lt
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

theorem gapHeight_tendsto : Tendsto gapHeight atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop N] with j hj
  refine hj.trans ?_
  unfold gapHeight
  rw [pow_two]
  calc
    j≤j+2 := by omega
    _ = (j+2)*1 := by simp
    _ ≤ (j+2)*(j+2) := Nat.mul_le_mul_left _ (by omega)

theorem rootError_cutoff_bound (j:ℕ) :
    rootError (realSeries coefficient) (cutoff j)≤(1/2:ℝ)^(gapHeight j) := by
  calc
    _ ≤ (2:ℝ)^(-((midpoint j:ℝ)/(cutoff j:ℝ))) :=
      rootError_of_dyadic_bound (cutoff_error j)
    _ = (1/2:ℝ)^(gapHeight j) := by
      rw [midpoint_div_cutoff,Real.rpow_neg_eq_inv_rpow,one_div,Real.rpow_natCast]

theorem rootError_cutoff_zero :
    Tendsto (fun j:ℕ=>rootError (realSeries coefficient) (cutoff j)) atTop (𝓝 0) := by
  apply squeeze_zero
    (fun j=>rootError_nonneg _ (cutoff j)) rootError_cutoff_bound
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).comp gapHeight_tendsto

theorem rootError_liminf_zero :
    liminf (rootError (realSeries coefficient)) atTop=0 := by
  apply le_antisymm
  · have hb : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·)
        (rootError (realSeries coefficient)) :=
      isBoundedUnder_of_eventually_ge (Eventually.of_forall (rootError_nonneg _))
    apply liminf_le_of_le hb
    intro b hb'
    exact ge_of_tendsto rootError_cutoff_zero (cutoff_tendsto.eventually hb')
  · have hc : (atTop : Filter ℕ).IsCoboundedUnder (· ≥ ·)
        (rootError (realSeries coefficient)) :=
      isCoboundedUnder_ge_of_eventually_le _ rootError_eventual_upper
    exact le_liminf_of_le hc (Eventually.of_forall (rootError_nonneg _))

end ErdosReddy1976
