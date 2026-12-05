module
public import ReddySchedule

@[expose] public section
noncomputable section
namespace ErdosReddy1976
open Finset Filter
open scoped BigOperators Topology

/-- All coefficients are strictly positive, including at the suppressed
gap indices. In a dense band they take their full scale value. -/
def coefficient (k : ℕ) : ℝ :=
  if k≤1 then 1
  else if k<midpoint (stage k) then
    min ((sizeScale k)^k)⁻¹
      (((2:ℝ)^(midpoint (stage k)+k))⁻¹*((gapRadius (stage k))^k)⁻¹)
  else ((sizeScale k)^k)⁻¹

theorem coefficient_zero : coefficient 0=1 := by simp [coefficient]
theorem coefficient_one : coefficient 1=1 := by simp [coefficient]

theorem coefficient_pos (k : ℕ) : 0<coefficient k := by
  unfold coefficient
  split
  · norm_num
  · split
    · exact lt_min (inv_pos.mpr (pow_pos (sizeScale_pos k) _))
        (mul_pos (inv_pos.mpr (by positivity)) (inv_pos.mpr (pow_pos (gapRadius_pos _) _)))
    · exact inv_pos.mpr (pow_pos (sizeScale_pos k) _)

theorem coefficient_le_scale (k : ℕ) : coefficient k≤((sizeScale k)^k)⁻¹ := by
  by_cases hk : k≤1
  · simp [coefficient,sizeScale,hk]
  · rw [coefficient,ite_eq_right hk]
    split
    · exact min_le_left _ _
    · exact le_rfl

theorem coefficient_positiveCoeffs : PositiveCoeffs coefficient := by
  refine ⟨coefficient_zero,fun k=>⟨coefficient_pos k,?_⟩⟩
  intro hk
  have hp : (0:ℝ)<(k:ℝ) := by exact_mod_cast hk
  exact (coefficient_le_scale k).trans
    ((inv_le_inv₀ (pow_pos (sizeScale_pos k) _) (pow_pos hp _)).2
      (pow_le_pow_left₀ hp.le (sizeScale_ge k) _))

theorem coefficient_gap {j k : ℕ} (hlo : cutoff j<k) (hmid : k<midpoint j) :
    coefficient k≤((2:ℝ)^(midpoint j+k))⁻¹*((gapRadius j)^k)⁻¹ := by
  have hh : k≤cutoff (j+1) := hmid.le.trans (midpoint_lt_cutoff j).le
  have hc := cutoff_pos j
  have hk : ¬k≤1 := by omega
  rw [coefficient,ite_eq_right hk,stage_eq_of_mem hlo hh,ite_eq_left hmid]
  exact min_le_right _ _

theorem coefficient_dense {j k : ℕ} (hmid : midpoint j≤k)
    (hhi : k≤cutoff (j+1)) : coefficient k=((sizeScale k)^k)⁻¹ := by
  have hlo := (cutoff_lt_midpoint j).trans_le hmid
  have hc := cutoff_pos j
  have hk : ¬k≤1 := by omega
  rw [coefficient,ite_eq_right hk,stage_eq_of_mem hlo hhi,
    ite_eq_right (not_lt_of_ge hmid)]

theorem coefficient_cutoff (j : ℕ) :
    coefficient (cutoff j)=(((cutoff j:ℝ))^(cutoff j))⁻¹ := by
  cases j with
  | zero => simp [cutoff,coefficient_one]
  | succ j =>
    rw [coefficient_dense (midpoint_lt_cutoff j).le le_rfl,sizeScale_cutoff]

theorem sizeScale_midpoint (j : ℕ) :
    sizeScale (midpoint j)=bandScale j*(midpoint j:ℝ) := by
  rw [sizeScale_stage (cutoff_lt_midpoint j) (midpoint_lt_cutoff j).le,
    localScale_midpoint]

/-- For two indices in a dense band, a factor 64 in degree gives a
factor at least 8 in scale, even during the return to the ordinary scale. -/
theorem sizeScale_dense_ratio {j k n : ℕ}
    (hk : midpoint j≤k) (hkn : 64*k≤n) (hn : n≤cutoff (j+1)) :
    8*sizeScale k≤sizeScale n := by
  have hp := midpoint_pos j
  have hle : k≤n := by omega
  have hnk : midpoint j≤n := hk.trans hle
  have hlo := (cutoff_lt_midpoint j).trans_le hk
  rw [sizeScale_stage hlo (hle.trans hn),
    sizeScale_stage (hlo.trans_le hle) hn]
  unfold localScale
  rw [ite_eq_right (not_lt_of_ge hk),ite_eq_right (not_lt_of_ge hnk)]
  have hreal : (64:ℝ)*(k:ℝ)≤(n:ℝ) := by exact_mod_cast hkn
  have h8 : (8:ℝ)*(k:ℝ)≤(n:ℝ) := by linarith
  have hsqrt : 8*Real.sqrt ((midpoint j:ℝ)*(k:ℝ))≤
      Real.sqrt ((midpoint j:ℝ)*(n:ℝ)) := by
    have hsqk := Real.sq_sqrt (show (0:ℝ)≤(midpoint j:ℝ)*(k:ℝ) by positivity)
    have hsqn := Real.sq_sqrt (show (0:ℝ)≤(midpoint j:ℝ)*(n:ℝ) by positivity)
    have hmul := mul_le_mul_of_nonneg_left hreal (show (0:ℝ)≤midpoint j by positivity)
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow,hsqk,hsqn]
    norm_num
    nlinarith only [hmul]
  have hmul := mul_le_mul_of_nonneg_left hsqrt (bandScale_pos j).le
  rcases le_total (k:ℝ) (bandScale j*Real.sqrt ((midpoint j:ℝ)*(k:ℝ))) with h|h
  · rw [max_eq_right h]
    calc
      _ = bandScale j*(8*Real.sqrt ((midpoint j:ℝ)*(k:ℝ))) := by ring
      _ ≤ bandScale j*Real.sqrt ((midpoint j:ℝ)*(n:ℝ)) := hmul
      _ ≤ _ := le_max_right _ _
  · rw [max_eq_left h]
    exact h8.trans (le_max_left _ _)

/-- Coefficient contribution controlled by any upper bound on x/scale. -/
theorem coefficient_term_le {k : ℕ} {x q : ℝ}
    (hx : 0≤x) (_hq : 0≤q) (hs : x≤q*sizeScale k) :
    coefficient k*x^k≤q^k := by
  have hb := sizeScale_pos k
  calc
    _ ≤ ((sizeScale k)^k)⁻¹*x^k :=
      mul_le_mul_of_nonneg_right (coefficient_le_scale k) (by positivity)
    _ = (x/sizeScale k)^k := by rw [div_pow,div_eq_mul_inv,mul_comm]
    _ ≤ q^k := pow_le_pow_left₀ (div_nonneg hx hb.le) ((div_le_iff₀ hb).2 hs) _

theorem coefficient_gap_term {j k : ℕ}
    (hlo : cutoff j<k) (hmid : k<midpoint j) :
    coefficient k*(gapRadius j)^k≤((2:ℝ)^(midpoint j+k))⁻¹ := by
  calc
    _ ≤ (((2:ℝ)^(midpoint j+k))⁻¹*((gapRadius j)^k)⁻¹)*(gapRadius j)^k :=
      mul_le_mul_of_nonneg_right (coefficient_gap hlo hmid) (pow_nonneg (gapRadius_pos j).le k)
    _ = _ := by rw [mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (gapRadius_pos j).ne'),mul_one]

theorem coefficient_dense_term_lower {j k : ℕ} (hk : midpoint j≤k)
    (hhi : k≤cutoff (j+1)) {x q:ℝ} (hq : 0≤q) (hx : q*sizeScale k≤x) :
    q^k≤coefficient k*x^k := by
  rw [coefficient_dense hk hhi]
  have hb := sizeScale_pos k
  calc
    _ ≤ (x/sizeScale k)^k := pow_le_pow_left₀ hq ((le_div_iff₀ hb).2 hx) _
    _ = _ := by rw [div_pow,div_eq_mul_inv,mul_comm]

end ErdosReddy1976
