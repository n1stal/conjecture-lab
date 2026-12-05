module
public import FixedChebSigned
@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Finset Set
open scoped BigOperators Classical

/-- Linear rather than smooth cutoffs suffice; only two-point control is needed. -/
def win (r s : ℝ) : ℝ := min 1 (max 0 (2-|s|/r))
def band (r s : ℝ) : ℝ := win r s - win (r/2) s

theorem win_mem (r s : ℝ) : 0 ≤ win r s ∧ win r s ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem win_one {r s : ℝ} (hr : 0<r) (h : |s|≤r) : win r s=1 := by
  apply min_eq_left
  apply le_trans _ (le_max_right _ _)
  have := (div_le_one hr).mpr h
  linarith

theorem win_zero {r s : ℝ} (hr : 0<r) (h : 2*r≤|s|) : win r s=0 := by
  have hh : 2≤|s|/r := (le_div_iff₀ hr).2 h
  simp [win,max_eq_left (show 2-|s|/r≤0 by linarith)]

theorem band_zero_near {r s : ℝ} (hr : 0<r) (h : |s|≤r/2) : band r s=0 := by
  rw [band,win_one hr (by linarith),win_one (by linarith) h,sub_self]

theorem band_zero_far {r s : ℝ} (hr : 0<r) (h : 2*r≤|s|) : band r s=0 := by
  rw [band,win_zero hr h,win_zero (by linarith) (by linarith),sub_self]

theorem band_abs_le (r s : ℝ) : |band r s|≤1 := by
  have h:=win_mem r s
  have g:=win_mem (r/2) s
  exact abs_le.mpr ⟨by dsimp [band]; linarith, by dsimp [band]; linarith⟩

private theorem abs_max_left (c a b : ℝ) : |max c a-max c b|≤|a-b| := by
  simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (a-b))] using
    abs_max_sub_max_le_max c a c b

private theorem abs_min_left (c a b : ℝ) : |min c a-min c b|≤|a-b| := by
  simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (a-b))] using
    abs_min_sub_min_le_max c a c b

theorem win_lip {r : ℝ} (hr : 0<r) (x y : ℝ) :
    |win r x-win r y| ≤ |x-y|/r := by
  apply (abs_min_left _ _ _).trans
  apply (abs_max_left _ _ _).trans
  rw [show (2-|x|/r)-(2-|y|/r)=(|y|-|x|)/r by ring,abs_div,abs_of_pos hr]
  exact div_le_div_of_nonneg_right ((abs_abs_sub_abs_le y x).trans_eq (abs_sub_comm y x)) hr.le

theorem band_lip {r : ℝ} (hr : 0<r) (x y : ℝ) :
    |band r x-band r y| ≤ 3*|x-y|/r := by
  rw [show band r x-band r y =
      (win r x-win r y)-(win (r/2) x-win (r/2) y) by unfold band; ring]
  apply (abs_sub _ _).trans
  have hh:=add_le_add (win_lip hr x y) (win_lip (show 0<r/2 by linarith) x y)
  exact hh.trans_eq (by ring)

/-- Globally nonsingular version of 1/y, retained without any approximation off a buffer. -/
def safeInv (d y : ℝ) : ℝ :=
  (max d y)⁻¹-(max d (-y))⁻¹ + max (-d) (min d y)/d^2

theorem safeInv_eq {d y : ℝ} (hd : 0<d) (hy : d≤|y|) : safeInv d y=y⁻¹ := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h] at hy
    simp only [safeInv,max_eq_right hy,max_eq_left (show -y≤d by linarith),
      min_eq_left hy,max_eq_right (show -d≤d by linarith)]
    field_simp [hd.ne', (lt_of_lt_of_le hd hy).ne'] <;> ring
  · rw [abs_of_neg h] at hy
    simp only [safeInv,max_eq_left (show y≤d by linarith),max_eq_right hy,
      min_eq_right (show y≤d by linarith),max_eq_left (show y≤ -d by linarith), inv_neg]
    field_simp [hd.ne', h.ne] <;> ring

private theorem invMax_abs {d : ℝ} (hd : 0<d) (x : ℝ) : |(max d x)⁻¹|≤1/d := by
  have hx : 0<max d x := lt_of_lt_of_le hd (le_max_left _ _)
  rw [abs_of_pos (inv_pos.mpr hx),←one_div]
  exact one_div_le_one_div_of_le hd (le_max_left _ _)

private theorem invMax_lip {d : ℝ} (hd : 0<d) (x y : ℝ) :
    |(max d x)⁻¹-(max d y)⁻¹| ≤ |x-y|/d^2 := by
  have hx : 0<max d x := lt_of_lt_of_le hd (le_max_left _ _)
  have hy : 0<max d y := lt_of_lt_of_le hd (le_max_left _ _)
  rw [inv_sub_inv hx.ne' hy.ne',abs_div,abs_of_pos (mul_pos hx hy),abs_sub_comm]
  apply div_le_div₀ (abs_nonneg _) (abs_max_left d x y) (sq_pos_of_pos hd)
  simpa only [pow_two] using mul_le_mul (le_max_left d x) (le_max_left d y) hd.le hx.le

theorem safeInv_abs {d : ℝ} (hd : 0<d) (x : ℝ) : |safeInv d x|≤3/d := by
  have hclip : |max (-d) (min d x)|≤d := abs_le.mpr
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have e : d/d^2 = 1/d := by field_simp [hd.ne']
  have hc:=div_le_div_of_nonneg_right hclip (sq_nonneg d)
  rw [e] at hc
  unfold safeInv
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (sq_pos_of_pos hd)]
  have hs:=(abs_sub (max d x)⁻¹ (max d (-x))⁻¹).trans (add_le_add (invMax_abs hd x) (invMax_abs hd (-x)))
  exact (add_le_add hs hc).trans_eq (by ring)

theorem safeInv_lip {d : ℝ} (hd : 0<d) (x y : ℝ) :
    |safeInv d x-safeInv d y|≤3*|x-y|/d^2 := by
  let A := fun z:ℝ => (max d z)⁻¹
  let B := fun z:ℝ => max (-d) (min d z)
  have ha:=invMax_lip hd x y
  have hb:=invMax_lip hd (-x) (-y)
  rw [neg_sub_neg,abs_sub_comm y x] at hb
  have hc : |B x-B y|≤|x-y| := (abs_max_left _ _ _).trans (abs_min_left _ _ _)
  have he: safeInv d x-safeInv d y =
    (A x-A y)-(A (-x)-A (-y))+(B x-B y)/d^2 := by dsimp [safeInv,A,B]; ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (sq_pos_of_pos hd)]
  have g:=add_le_add ((abs_sub _ _).trans (add_le_add ha hb)) (div_le_div_of_nonneg_right hc (sq_nonneg d))
  exact g.trans_eq (by ring)

end Erdos1991Cesaro.FixedCheb
