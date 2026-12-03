import FranklMaxLogInterval
namespace FranklMaxCert
set_option maxHeartbeats 500000
/-- The diagonal entropy defect has a cancelling identity at x=1; unlike termwise
interval subtraction its relative endpoint estimate remains uniform. -/
theorem J_endpoint_upper {x:ℝ} (hx:0<x) (hx1:x<1) :
    x*Real.binEntropy x-Real.binEntropy (x^2)/2 ≤ (1-x)*Real.log 2:=by
  have hminus:0<1-x:=sub_pos.mpr hx1
  have hplus:0<1+x:=by linarith
  have hid:2*(x*Real.binEntropy x-Real.binEntropy (x^2)/2) =
      (1-x)^2*Real.log (1-x)+(1-x^2)*Real.log (1+x):=by
    simp only [Real.binEntropy,Real.log_inv,Real.log_pow]
    rw [show 1-x^2=(1-x)*(1+x) by ring,Real.log_mul hminus.ne' hplus.ne']
    ring
  have hlm:Real.log (1-x)≤0:=Real.log_nonpos hminus.le (by linarith)
  have hlp:Real.log (1+x)≤Real.log 2:=Real.log_le_log hplus (by linarith)
  have hx2:0≤1-x^2:=by nlinarith only [mul_nonneg hminus.le hplus.le]
  have hl2:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  have bound:=mul_le_mul_of_nonneg_left hlp hx2
  have hfac:1-x^2≤2*(1-x):=by nlinarith [sq_nonneg (1-x)]
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-x)) hlm,mul_le_mul_of_nonneg_right hfac hl2]

theorem h_big_tail {x:ℝ} (hx:127/128≤x) (hx1:x<1):
    7*(1-x)*Real.log 2≤Real.binEntropy x:=by
  have hx0:0<x:=by linarith
  have hm:0<1-x:=sub_pos.mpr hx1
  have hine:128≤(1-x)⁻¹:=(le_inv_comm₀ (by norm_num) hm).2 (by norm_num;linarith)
  have hln:=Real.log_le_log (show (0:ℝ)<128 by norm_num) hine
  rw [show (128:ℝ)=(2:ℝ)^7 by norm_num,Real.log_pow] at hln
  have hxlog:0≤Real.log x⁻¹:=Real.log_nonneg ((one_le_inv₀ hx0).2 hx1.le)
  have hh:=mul_le_mul_of_nonneg_left hln hm.le
  unfold Real.binEntropy;simp only [Nat.cast_ofNat] at hh;linarith [mul_nonneg hx0.le hxlog]

theorem high_tail_inequality {x:ℝ} (hx:127/128≤x) (hx1:x≤1):
    ((46467/50000:ℝ)*x-183/2000)*Real.binEntropy x≤Real.binEntropy (x^2)/2:=by
  rcases eq_or_lt_of_le hx1 with rfl|ht
  · simp
  have h0:0<x:=by linarith
  have hh:=Real.binEntropy_nonneg h0.le ht.le
  have margin:(1:ℝ)/7≤(1-46467/50000)*x+183/2000:=by linarith
  have hbound:=mul_le_mul_of_nonneg_right margin hh
  linarith [h_big_tail hx ht,J_endpoint_upper h0 ht]

theorem low_tail_inequality {x:ℝ} (hx:0≤x) (hx1:x≤1/16):
    ((46467/50000:ℝ)*x-183/2000)*Real.binEntropy x≤Real.binEntropy (x^2)/2:=by
  have ht:x≤1:=by linarith
  have hsq:x^2≤1:=by nlinarith [mul_nonneg (show 0≤1-x by linarith) (show 0≤1+x by linarith)]
  apply le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.binEntropy_nonneg hx ht))
  exact div_nonneg (Real.binEntropy_nonneg (sq_nonneg _) hsq) (by norm_num)
#print axioms high_tail_inequality
#print axioms low_tail_inequality
end FranklMaxCert
