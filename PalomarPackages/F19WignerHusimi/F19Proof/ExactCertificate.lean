module
public import F19Proof.PhysicalModel
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
/-! Exact rational certificate for the finite witness.
No floating-point comparisons or external evaluator. -/
namespace F19
noncomputable section
open Finset
open scoped BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 600000

theorem pi_lt_22_7 : Real.pi < (22:ℝ)/7 := by linarith [Real.pi_lt_d4]
theorem sqrt2_lo : (141421:ℝ)/100000 < Real.sqrt 2 :=
  (Real.lt_sqrt (by norm_num)).2 (by norm_num)
theorem sqrt2_hi : Real.sqrt 2 < (141422:ℝ)/100000 :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
theorem sqrt3_lo : (173205:ℝ)/100000 < Real.sqrt 3 :=
  (Real.lt_sqrt (by norm_num)).2 (by norm_num)
theorem sqrt6_lo : (244948:ℝ)/100000 < Real.sqrt 6 :=
  (Real.lt_sqrt (by norm_num)).2 (by norm_num)

theorem sin_twelve :
    Real.sin (Real.pi/12)=(Real.sqrt 6-Real.sqrt 2)/4 := by
  rw [show Real.pi/12=Real.pi/3-Real.pi/4 by ring,Real.sin_sub,
    Real.sin_pi_div_three,Real.cos_pi_div_four,Real.cos_pi_div_three,Real.sin_pi_div_four]
  have hs : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤3)]
    norm_num
  linear_combination hs / 4

theorem sin_five_twelve :
    Real.sin (5*Real.pi/12)=(Real.sqrt 6+Real.sqrt 2)/4 := by
  rw [show 5*Real.pi/12=Real.pi/4+Real.pi/6 by ring,Real.sin_add,
    Real.sin_pi_div_four,Real.cos_pi_div_six,Real.cos_pi_div_four,Real.sin_pi_div_six]
  have hs : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  linear_combination hs / 4

def sinePower (t:ℝ):ℝ := Real.sqrt (|Real.sin t|^3)

theorem sinePower_gt {t a b:ℝ} (ha:0≤a) (hb:0≤b)
    (h:a≤Real.sin t) (hs:b^2<a^3):b<sinePower t := by
  unfold sinePower
  rw [abs_of_nonneg (ha.trans h)]
  exact (Real.lt_sqrt hb).2 (hs.trans_le (pow_le_pow_left₀ ha h 3))

theorem sin1_cert : (13166:ℝ)/100000 < sinePower (Real.pi/12) := by
  apply sinePower_gt (a:=(25881:ℝ)/100000) (by norm_num) (by norm_num)
  · rw [sin_twelve]
    linarith [sqrt6_lo,sqrt2_hi]
  · norm_num

theorem sin2_cert : (35354:ℝ)/100000 < sinePower (Real.pi/6) := by
  apply sinePower_gt (a:=(50000:ℝ)/100000) (by norm_num) (by norm_num)
  · rw [Real.sin_pi_div_six]; norm_num
  · norm_num

theorem sin3_cert : (59459:ℝ)/100000 < sinePower (Real.pi/4) := by
  apply sinePower_gt (a:=(70710:ℝ)/100000) (by norm_num) (by norm_num)
  · rw [Real.sin_pi_div_four]; linarith [sqrt2_lo]
  · norm_num

theorem sin4_cert : (80591:ℝ)/100000 < sinePower (Real.pi/3) := by
  apply sinePower_gt (a:=(86602:ℝ)/100000) (by norm_num) (by norm_num)
  · rw [Real.sin_pi_div_three]; linarith [sqrt3_lo]
  · norm_num

theorem sin5_cert : (94931:ℝ)/100000 < sinePower (5*Real.pi/12) := by
  apply sinePower_gt (a:=(96592:ℝ)/100000) (by norm_num) (by norm_num)
  · rw [sin_five_twelve]; linarith [sqrt6_lo,sqrt2_lo]
  · norm_num

theorem sinePower_pi_sub (t:ℝ):sinePower (Real.pi-t)=sinePower t := by
  simp [sinePower,Real.sin_pi_sub]
theorem sinePower_half_pi : sinePower (Real.pi/2)=1 := by
  norm_num [sinePower,Real.sin_pi_div_two]

def cyclicMean : ℝ :=
  (2*(sinePower (Real.pi/12)+sinePower (Real.pi/6)+sinePower (Real.pi/4)+
      sinePower (Real.pi/3)+sinePower (5*Real.pi/12))+1)/12

theorem cyclicMean_gt : (667002:ℝ)/1200000 < cyclicMean := by
  unfold cyclicMean
  linarith [sin1_cert,sin2_cert,sin3_cert,sin4_cert,sin5_cert]

theorem explicit_rational_gap :
    1 < (4*((141421:ℝ)/100000)*((667002:ℝ)/1200000)/(22/7))*
      (9998/10001)*(99999999/100000000) := by norm_num

theorem phase_error_small :
    Real.pi/2*(88*(100:ℝ)^13/(10:ℝ)^40)+
       Real.pi*(384*(100:ℝ)^14/((10:ℝ)^40)^2) < 1/100000000 := by
  have hp:=pi_lt_22_7
  norm_num
  linarith

theorem scalar_ratio_gt :
    1 < (4*Real.sqrt 2/Real.pi)*cyclicMean*(9998/10001)*(99999999/100000000) := by
  have hm : 0 < cyclicMean := lt_trans (by norm_num) cyclicMean_gt
  have ha : (4*((141421:ℝ)/100000)*((667002:ℝ)/1200000)/(22/7)) <
      4*Real.sqrt 2*cyclicMean/Real.pi := by
    have ht : 4*((141421:ℝ)/100000)*((667002:ℝ)/1200000) <
        4*Real.sqrt 2*cyclicMean := by
      gcongr
      · exact sqrt2_lo
      · exact cyclicMean_gt
    calc
      _ < 4*Real.sqrt 2*cyclicMean/(22/7) :=
        div_lt_div_of_pos_right ht (by norm_num)
      _ < _ := by
        apply div_lt_div_of_pos_left
        · positivity
        · exact Real.pi_pos
        · exact pi_lt_22_7
  have hmul := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right ha (by norm_num:(0:ℝ)<9998/10001))
    (by norm_num:(0:ℝ)<99999999/100000000)
  have hEq : 4*Real.sqrt 2*cyclicMean/Real.pi = (4*Real.sqrt 2/Real.pi)*cyclicMean := by ring
  rw [hEq] at hmul
  exact explicit_rational_gap.trans hmul

end
end F19
