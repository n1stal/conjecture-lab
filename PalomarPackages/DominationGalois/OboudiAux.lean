module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace OboudiAux
noncomputable section
open Real
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem log_pow_lower (r y L : ℝ) (k : ℕ)
    (hr : 1 ≤ r) (hry : r^k ≤ y) (hL : L < (k:ℝ)*(2*(r-1)/(r+1))) :
    L < Real.log y := by
  have h := Real.le_log_one_add_of_nonneg (x := r-1) (sub_nonneg.mpr hr)
  have h' : 2*(r-1)/(r+1) ≤ Real.log r := by
    convert h using 2 <;> ring
  apply lt_of_lt_of_le hL
  calc
    (k:ℝ)*(2*(r-1)/(r+1)) ≤ k * Real.log r := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg k)
    _ = Real.log (r^k) := (Real.log_pow r k).symm
    _ ≤ Real.log y := Real.log_le_log (pow_pos (by linarith) _) hry

private theorem log_two_lo : (69/100:ℝ) < Real.log 2 := by
  apply log_pow_lower (12599/10000) 2 _ 3 <;> norm_num
private theorem log_two_hi : Real.log 2 < (7/10:ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<2)]
  have h := Real.sum_le_exp_of_nonneg (x:= (7/10:ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith
private theorem log_50_13 : (67/50:ℝ) < Real.log (50/13) :=
  log_pow_lower (2503/2000) _ _ 6 (by norm_num) (by norm_num) (by norm_num)
private theorem log_4_3 : (7/25:ℝ) < Real.log (4/3) :=
  log_pow_lower (133/100) _ _ 1 (by norm_num) (by norm_num) (by norm_num)
private theorem log_16_5 : (23/20:ℝ) < Real.log (16/5) :=
  log_pow_lower (167/125) _ _ 4 (by norm_num) (by norm_num) (by norm_num)
private theorem log_100_49 : (7/10:ℝ) < Real.log (100/49) :=
  log_pow_lower (57/40) _ _ 2 (by norm_num) (by norm_num) (by norm_num)
private theorem log_25_13 : (16/25:ℝ) < Real.log (25/13) :=
  log_pow_lower (1381/1000) _ _ 2 (by norm_num) (by norm_num) (by norm_num)
private theorem log_10000_2299 : (29/20:ℝ) < Real.log (10000/2299) :=
  log_pow_lower (1443/1000) _ _ 4 (by norm_num) (by norm_num) (by norm_num)
private theorem log_59_20 : Real.log (59/20) < (109/100:ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<59/20)]
  have h := Real.sum_le_exp_of_nonneg (x:= (109/100:ℝ)) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith
private theorem log_39_20 : Real.log (39/20) < (67/100:ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<39/20)]
  have h := Real.sum_le_exp_of_nonneg (x:= (67/100:ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

def c : ℝ := 1/(2*Real.log 2)
def b : ℝ := 11/10-c/2
def q (x:ℝ) : ℝ := x^2-3*x+1

theorem c_bounds : 5/7 ≤ c ∧ c ≤ 50/69 := by
  have hpos : 0 < 2*Real.log 2 := by linarith [log_two_lo]
  unfold c
  constructor
  · rw [le_div_iff₀ hpos]; linarith [log_two_hi]
  · rw [div_le_iff₀ hpos]; linarith [log_two_lo]
theorem b_bounds : 11/10-25/69 ≤ b ∧ b ≤ 11/10-5/14 := by
  unfold b
  constructor <;> linarith [c_bounds.1,c_bounds.2]
theorem c_pos : 0<c := by linarith [c_bounds.1]
theorem b_pos : 0<b := by linarith [b_bounds.1]

def F (x:ℝ) : ℝ := x-3/2-c*Real.log x-b*Real.log (x-1)-(1/10)*Real.log (q x)
def slope (y:ℝ) : ℝ := 1-c/y-b/(y-1)-(1/10)*(2*y-3)/(q y)

def a : ℝ := (3-Real.sqrt 5)/2
def z : ℝ := (3+Real.sqrt 5)/2

theorem alpha_beta_bounds : 13/50 < a ∧ a < 12/25 ∧ 2 < z ∧ z < 29/10 := by
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have hnn := Real.sqrt_nonneg 5
  unfold a z
  constructor
  · nlinarith [sq_nonneg (Real.sqrt 5 - (62/25:ℝ))]
  constructor
  · nlinarith [sq_nonneg (Real.sqrt 5 - (51/25:ℝ))]
  constructor <;> nlinarith

theorem q_factor (x:ℝ) : q x = (x-a)*(x-z) := by
  unfold q a z
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]

private theorem log_tangent {x y:ℝ} (hy : y≠0) (hxy : 0<x/y) :
    Real.log x-Real.log y ≤ (x-y)/y := by
  have hx : x≠0 := by intro h; simp [h] at hxy
  have h := Real.log_le_sub_one_of_pos hxy
  rw [Real.log_div hx hy] at h
  rw [sub_div, div_self hy]
  exact h

private theorem log_tangent_strict {x y:ℝ} (hy : y≠0) (hxy : 0<x/y) (hne : x≠y) :
    Real.log x-Real.log y < (x-y)/y := by
  have hx : x≠0 := by intro h; simp [h] at hxy
  have hh : x/y≠1 := by intro he; apply hne; exact (div_eq_one_iff_eq hy).mp he
  have h := Real.log_lt_sub_one_of_pos hxy hh
  rw [Real.log_div hx hy] at h
  rw [sub_div, div_self hy]
  exact h

private theorem log_q_tangent {x y:ℝ}
    (ha : 0 < (x-a)/(y-a)) (hz : 0 < (x-z)/(y-z)) :
    Real.log (q x)-Real.log (q y) ≤ (x-y)*(2*y-3)/(q y) := by
  have ya : y-a≠0 := by intro he; simp [he] at ha
  have yz : y-z≠0 := by intro he; simp [he] at hz
  have xa : x-a≠0 := by intro he; simp [he] at ha
  have xz : x-z≠0 := by intro he; simp [he] at hz
  have h1 := log_tangent ya ha
  have h2 := log_tangent yz hz
  rw [q_factor x,q_factor y, Real.log_mul xa xz, Real.log_mul ya yz]
  have he : (x-a-(y-a))/(y-a)+(x-z-(y-z))/(y-z) = (x-y)*(2*y-3)/((y-a)*(y-z)) := by
    have hsum : a+z=3 := by unfold a z; ring
    field_simp [ya,yz]
    linear_combination (x-y)*(-hsum)
  linarith

private theorem F_tangent {x y : ℝ} (hx:0<x) (hy:0<y)
    (h1:0<(x-1)/(y-1)) (ha:0<(x-a)/(y-a)) (hz:0<(x-z)/(y-z)) :
    F y + slope y*(x-y) ≤ F x := by
  have hy1 : y-1≠0 := by intro he; simp [he] at h1
  have hA := log_tangent hy.ne' (div_pos hx hy)
  have hB := log_tangent hy1 h1
  have hQ := log_q_tangent ha hz
  have hA' := mul_le_mul_of_nonneg_left hA c_pos.le
  have hB' := mul_le_mul_of_nonneg_left hB b_pos.le
  have hQ' := mul_le_mul_of_nonneg_left hQ (by norm_num : (0:ℝ)≤1/10)
  unfold F slope
  ring_nf at hA' hB' hQ' ⊢
  linarith only [hA',hB',hQ']

private theorem F_tangent_strict {x y : ℝ} (hx:0<x) (hy:0<y) (hne:x≠y)
    (h1:0<(x-1)/(y-1)) (ha:0<(x-a)/(y-a)) (hz:0<(x-z)/(y-z)) :
    F y + slope y*(x-y) < F x := by
  have hy1 : y-1≠0 := by intro he; simp [he] at h1
  have hA := log_tangent_strict hy.ne' (div_pos hx hy) hne
  have hB := log_tangent hy1 h1
  have hQ := log_q_tangent ha hz
  have hA' := mul_lt_mul_of_pos_left hA c_pos
  have hB' := mul_le_mul_of_nonneg_left hB b_pos.le
  have hQ' := mul_le_mul_of_nonneg_left hQ (by norm_num : (0:ℝ)≤1/10)
  unfold F slope
  ring_nf at hA' hB' hQ' ⊢
  linarith only [hA',hB',hQ']

private theorem log_le_neg {x y L : ℝ} (hx : 0<x) (hxy : x ≤ y⁻¹)
    (hy : L ≤ Real.log y) : Real.log x ≤ -L := by
  calc
    Real.log x ≤ Real.log y⁻¹ := Real.log_le_log hx hxy
    _ = -Real.log y := Real.log_inv _
    _ ≤ -L := neg_le_neg hy

private theorem F_two : F 2=0 := by
  have hlog : Real.log 2≠0 := by linarith [log_two_lo]
  norm_num [F,q,Real.log_neg_eq_log, c]
  field_simp
  ring

private theorem slope_two : slope 2=0 := by
  norm_num [slope,q,b]

private theorem bracket1 (x:ℝ) (hL:1/4≤x) (hU:x≤13/50) : 0<F x := by
  have hX : Real.log x≤-(67/50) := log_le_neg (by linarith) (by norm_num; linarith) log_50_13.le
  have hY : Real.log (x-1)≤-(7/25) := by
    rw [←Real.log_neg_eq_log (x-1)]
    exact log_le_neg (by linarith) (by norm_num; linarith) log_4_3.le
  have hqpos : 0<q x := by
    rw [q_factor]
    exact mul_pos_of_neg_of_neg (by linarith [alpha_beta_bounds.1]) (by linarith [alpha_beta_bounds.2.2.1])
  have hqbound : q x≤(5/16:ℝ) := by
    unfold q
    nlinarith [mul_nonneg (by linarith : 0≤x-1/4) (by linarith : 0≤3-x-1/4)]
  have hQ : Real.log (q x)≤-(23/20) := log_le_neg hqpos (by norm_num; exact hqbound) log_16_5.le
  have hCX := mul_le_mul_of_nonneg_left hX c_pos.le
  have hBY := mul_le_mul_of_nonneg_left hY b_pos.le
  unfold F
  linarith [c_bounds.1,b_bounds.1]

private theorem bracket2 (x:ℝ) (hL:12/25≤x) (hU:x≤49/100) : 0<F x := by
  have hX : Real.log x≤-(7/10) := log_le_neg (by linarith) (by norm_num; linarith) log_100_49.le
  have hY : Real.log (x-1)≤-(16/25) := by
    rw [←Real.log_neg_eq_log (x-1)]
    exact log_le_neg (by linarith) (by norm_num; linarith) log_25_13.le
  have hqneg : 0< -q x := by
    rw [q_factor]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (by linarith [alpha_beta_bounds.2.1]) (by linarith [alpha_beta_bounds.2.2.1]))
  have hqbound : -q x≤(2299/10000:ℝ) := by
    unfold q
    nlinarith [mul_nonneg (by linarith : 0≤49/100-x) (by linarith : 0≤3-x-49/100)]
  have hQ : Real.log (q x)≤-(29/20) := by
    rw [←Real.log_neg_eq_log (q x)]
    exact log_le_neg hqneg (by norm_num; exact hqbound) log_10000_2299.le
  have hCX := mul_le_mul_of_nonneg_left hX c_pos.le
  have hBY := mul_le_mul_of_nonneg_left hY b_pos.le
  unfold F
  linarith [c_bounds.1,b_bounds.1]

private theorem bracket3 (x:ℝ) (hL:29/10≤x) (hU:x≤59/20) : 0<F x := by
  have hX : Real.log x≤109/100 := (Real.log_le_log (by linarith : 0<x) hU).trans log_59_20.le
  have hY : Real.log (x-1)≤67/100 := (Real.log_le_log (by linarith : 0<x-1) (by linarith : x-1≤39/20)).trans log_39_20.le
  have hqpos : 0<q x := by
    rw [q_factor]
    exact mul_pos (by linarith [alpha_beta_bounds.2.1]) (by linarith [alpha_beta_bounds.2.2.2])
  have hqU : q x≤1 := by unfold q; nlinarith [mul_nonneg (by linarith : 0≤x) (by linarith : 0≤3-x)]
  have hQ : Real.log (q x)≤0 := Real.log_nonpos hqpos.le hqU
  have hCX := mul_le_mul_of_nonneg_left hX c_pos.le
  have hBY := mul_le_mul_of_nonneg_left hY b_pos.le
  unfold F
  linarith [c_bounds.2,b_bounds.2]

private theorem slope_l1 : slope (1/4)<0 := by norm_num [slope,q,b]; linarith [c_bounds.1,c_bounds.2]
private theorem slope_r1 : 0<slope (13/50) := by norm_num [slope,q,b]; linarith [c_bounds.1,c_bounds.2]
private theorem slope_l2 : slope (12/25)<0 := by norm_num [slope,q,b]; linarith [c_bounds.1,c_bounds.2]
private theorem slope_r2 : 0<slope (49/100) := by norm_num [slope,q,b]; linarith [c_bounds.1,c_bounds.2]
private theorem slope_l3 : slope (29/10)<0 := by norm_num [slope,q,b]; linarith [c_bounds.1,c_bounds.2]
private theorem slope_r3 : 0<slope (59/20) := by norm_num [slope,q,b]; linarith [c_bounds.1,c_bounds.2]

private theorem tangent1 {x y:ℝ} (hx:0<x) (hxa:x<a) (hy:0<y) (hya:y<a) :
  F y+slope y*(x-y)≤F x := by
  apply F_tangent hx hy
  · exact div_pos_of_neg_of_neg (by linarith [alpha_beta_bounds.2.1]) (by linarith [alpha_beta_bounds.2.1])
  · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact div_pos_of_neg_of_neg (by linarith [alpha_beta_bounds.2.1,alpha_beta_bounds.2.2.1]) (by linarith [alpha_beta_bounds.2.1,alpha_beta_bounds.2.2.1])

private theorem tangent2 {x y:ℝ} (hxa:a<x) (hx:x<1) (hya:a<y) (hy:y<1) :
  F y+slope y*(x-y)≤F x := by
  apply F_tangent (by linarith [alpha_beta_bounds.1]) (by linarith [alpha_beta_bounds.1])
  · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · exact div_pos (by linarith) (by linarith)
  · exact div_pos_of_neg_of_neg (by linarith [alpha_beta_bounds.2.2.1]) (by linarith [alpha_beta_bounds.2.2.1])

private theorem tangent3 {x y:ℝ} (hx:z<x) (hy:z<y) :
  F y+slope y*(x-y)≤F x := by
  apply F_tangent (by linarith [alpha_beta_bounds.2.2.1]) (by linarith [alpha_beta_bounds.2.2.1])
  · exact div_pos (by linarith [alpha_beta_bounds.2.2.1]) (by linarith [alpha_beta_bounds.2.2.1])
  · exact div_pos (by linarith [alpha_beta_bounds.2.1,alpha_beta_bounds.2.2.1]) (by linarith [alpha_beta_bounds.2.1,alpha_beta_bounds.2.2.1])
  · exact div_pos (by linarith) (by linarith)

private theorem pos_interval1 (x:ℝ) (hx:0<x) (hxa:x<a) : 0<F x := by
  by_cases hL:x<1/4
  · have H := tangent1 hx hxa (y:=1/4) (by norm_num) (by linarith [alpha_beta_bounds.1])
    have hP := mul_pos_of_neg_of_neg slope_l1 (by linarith : x-1/4<0)
    linarith [bracket1 (1/4) (by norm_num) (by norm_num)]
  by_cases hR:13/50<x
  · have H := tangent1 hx hxa (y:=13/50) (by norm_num) alpha_beta_bounds.1
    have hP := mul_pos slope_r1 (by linarith : 0<x-13/50)
    linarith [bracket1 (13/50) (by norm_num) (by norm_num)]
  exact bracket1 x (le_of_not_gt hL) (le_of_not_gt hR)

private theorem pos_interval2 (x:ℝ) (hxa:a<x) (hx:x<1) : 0<F x := by
  by_cases hL:x<12/25
  · have H := tangent2 hxa hx (y:=12/25) alpha_beta_bounds.2.1 (by norm_num)
    have hP := mul_pos_of_neg_of_neg slope_l2 (by linarith : x-12/25<0)
    linarith [bracket2 (12/25) (by norm_num) (by norm_num)]
  by_cases hR:49/100<x
  · have H := tangent2 hxa hx (y:=49/100) (by linarith [alpha_beta_bounds.2.1]) (by norm_num)
    have hP := mul_pos slope_r2 (by linarith : 0<x-49/100)
    linarith [bracket2 (49/100) (by norm_num) (by norm_num)]
  exact bracket2 x (le_of_not_gt hL) (le_of_not_gt hR)

private theorem pos_interval3 (x:ℝ) (hx:z<x) : 0<F x := by
  by_cases hL:x<29/10
  · have H := tangent3 hx (y:=29/10) alpha_beta_bounds.2.2.2
    have hP := mul_pos_of_neg_of_neg slope_l3 (by linarith : x-29/10<0)
    linarith [bracket3 (29/10) (by norm_num) (by norm_num)]
  by_cases hR:59/20<x
  · have H := tangent3 hx (y:=59/20) (by linarith [alpha_beta_bounds.2.2.2])
    have hP := mul_pos slope_r3 (by linarith : 0<x-59/20)
    linarith [bracket3 (59/20) (by norm_num) (by norm_num)]
  exact bracket3 x (le_of_not_gt hL) (le_of_not_gt hR)

theorem auxiliary_positive (x:ℝ) (hx:0<x) (h1:x≠1) (hq:q x≠0) (h2:x≠2) : 0<F x := by
  have ha:x≠a := by intro he; apply hq; rw [q_factor,he,sub_self,zero_mul]
  have hz:x≠z := by intro he; apply hq; rw [q_factor,he,sub_self,mul_zero]
  rcases lt_or_gt_of_ne ha with hxa|hxa
  · exact pos_interval1 x hx hxa
  rcases lt_or_gt_of_ne h1 with hx1|hx1
  · exact pos_interval2 x hxa hx1
  rcases lt_or_gt_of_ne hz with hxz|hxz
  · have H := F_tangent_strict hx (y:=2) (by norm_num) h2
        (div_pos (by linarith) (by norm_num))
        (div_pos (by linarith [alpha_beta_bounds.2.1]) (by linarith [alpha_beta_bounds.2.1]))
        (div_pos_of_neg_of_neg (by linarith) (by linarith [alpha_beta_bounds.2.2.1]))
    rw [F_two,slope_two,zero_mul,add_zero] at H
    exact H
  · exact pos_interval3 x hxz
#print axioms auxiliary_positive
end
end OboudiAux
