module

public import OriginBase

@[expose] public section

noncomputable section

namespace Erdos1976Origin

open Complex

private theorem re_neg_pow_seven (z : ℂ) :
    (-(z^7)).re = 7*z.re*z.im^6-35*z.re^3*z.im^4+21*z.re^5*z.im^2-z.re^7 := by
  simp only [Complex.neg_re, pow_succ, pow_zero, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im]
  ring

private theorem leading_bound (x y : ℝ) (hx : 0 ≤ x) :
    7*x*y^6-35*x^3*y^4+21*x^5*y^2-x^7 ≥ x*y^6-3000*x^7 := by
  have h₀ : 0 ≤ x*y^6 := by positivity
  have h₁ : 0 ≤ x^5*y^2 := by positivity
  have h₂ : 0 ≤ x^7 := by positivity
  by_cases h : 9*x^2 ≤ y^2
  · have hh := mul_le_mul_of_nonneg_left h (show 0≤x*y^4 by positivity)
    nlinarith
  · have hs := pow_le_pow_left₀ (sq_nonneg y) (le_of_lt (lt_of_not_ge h)) 2
    have hh := mul_le_mul_of_nonneg_left hs (show 0≤x^3 by positivity)
    nlinarith

private theorem norm_pow_bound (u : ℝ) (hu : 0 ≤ u) (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 6) :
    u^k ≤ u^2+u^6 := by
  by_cases h : u ≤ 1
  · have hh := pow_le_pow_of_le_one hu h hk
    nlinarith [show 0≤u^6 by positivity]
  · have hh := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge h)) hk'
    nlinarith [sq_nonneg u]

private theorem delta_norm_bound (z : ℂ) : ‖D z-z‖ ≤ 153*(‖z‖^2+‖z‖^6) := by
  have he : D z-z = -z^6+12*(z^2-z^5)+64*(z^3-z^4) := by unfold D; ring
  rw [he]
  have h12 : ‖(12:ℂ)*(z^2-z^5)‖ ≤ 12*(‖z‖^2+‖z‖^5) := by
    rw [norm_mul]
    have h := norm_sub_le (z^2) (z^5)
    norm_num [norm_pow] at h ⊢
    linarith
  have h64 : ‖(64:ℂ)*(z^3-z^4)‖ ≤ 64*(‖z‖^3+‖z‖^4) := by
    rw [norm_mul]
    have h := norm_sub_le (z^3) (z^4)
    norm_num [norm_pow] at h ⊢
    linarith
  have H := norm_add_le (-z^6+12*(z^2-z^5)) (64*(z^3-z^4))
  have H' := norm_add_le (-z^6) (12*(z^2-z^5))
  simp only [norm_neg,norm_pow] at H'
  have h₂ := norm_pow_bound ‖z‖ (norm_nonneg z) 2 (by decide) (by decide)
  have h₃ := norm_pow_bound ‖z‖ (norm_nonneg z) 3 (by decide) (by decide)
  have h₄ := norm_pow_bound ‖z‖ (norm_nonneg z) 4 (by decide) (by decide)
  have h₅ := norm_pow_bound ‖z‖ (norm_nonneg z) 5 (by decide) (by decide)
  have h₆ := norm_pow_bound ‖z‖ (norm_nonneg z) 6 (by decide) (by decide)
  linarith

private theorem delta_re_bound (z : ℂ) (hx0 : 0 ≤ z.re) (hx1 : z.re ≤ 1) :
    (D z).re ≥ z.re-765*(z.re^2+z.im^2+z.im^6) := by
  have hn2 : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [←Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hn6 : ‖z‖^6 = (z.re^2+z.im^2)^3 := by rw [←hn2]; ring
  have hb : (z.re^2+z.im^2)^3 ≤ 4*(z.re^6+z.im^6) := by
    have hh := mul_nonneg (show 0≤z.re^2+z.im^2 by positivity)
      (sq_nonneg (z.re^2-z.im^2))
    nlinarith
  have hx6 : z.re^6 ≤ z.re^2 := pow_le_pow_of_le_one hx0 hx1 (by decide)
  have h := delta_norm_bound z
  rw [hn2,hn6] at h
  have hr := (abs_le.mp (Complex.abs_re_le_norm (D z-z))).1
  rw [Complex.sub_re] at hr
  have hh : ‖D z-z‖ ≤ 765*(z.re^2+z.im^2+z.im^6) := h.trans (by nlinarith [sq_nonneg z.im, show 0≤z.im^6 by positivity])
  linarith

private theorem small_remainder (y : ℝ) :
    765*eps*(cutX^2+y^2+y^6) ≤ (1/100)*(eps*cutX+cutX*y^6) := by
  have heps := eps_pos
  have hx := cutX_pos
  have h₀ : 0≤eps*cutX := by positivity
  have h₁ : 0≤cutX*y^6 := by positivity
  have h₂ : 765*eps*cutX^2 ≤ (1/1000)*(eps*cutX) := by norm_num [eps,cutX]
  have h₃ : 765*eps*y^6 ≤ (1/1000)*(cutX*y^6) := by
    have hc : 765*eps ≤ (1/1000)*cutX := by norm_num [eps,cutX]
    have hh := mul_le_mul_of_nonneg_right hc (show 0≤y^6 by positivity)
    nlinarith
  by_cases hy : y^2 ≤ cutX^2
  · have hh := mul_le_mul_of_nonneg_left hy (show 0≤765*eps by positivity)
    nlinarith
  · have hy' : cutX^2 ≤ y^2 := le_of_lt (lt_of_not_ge hy)
    have hs := pow_le_pow_left₀ (sq_nonneg cutX) hy' 2
    have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg y)
    have hc : 765*eps ≤ (1/1000)*cutX^5 := by norm_num [eps,cutX]
    have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg y)
    have hm' := mul_le_mul_of_nonneg_left hh (show 0≤(1/1000:ℝ)*cutX by positivity)
    nlinarith

/-- The exact forbidden line in the actual closed unit sublevel. -/
theorem line_forbidden (z : ℂ) (hz : z.re = cutX) : 1 < ‖P z‖ := by
  have hcut : cutX ≤ 1 := by norm_num [cutX]
  have hD := delta_re_bound z (by rw [hz]; exact cutX_pos.le) (by rw [hz]; exact hcut)
  have hlead := leading_bound z.re z.im (by rw [hz]; exact cutX_pos.le)
  rw [←re_neg_pow_seven] at hlead
  have hP : (P z).re = 1+(-(z^7)).re+eps*(D z).re := by
    simp [P, Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re] <;> ring
  rw [hz] at hD
  have hsmall := small_remainder z.im
  have hm := mul_le_mul_of_nonneg_left hD eps_pos.le
  have hconstant : 3000*cutX^7 < (1/2)*(eps*cutX) := by norm_num [cutX,eps]
  have hpositive : 0 < eps*cutX := mul_pos eps_pos cutX_pos
  have hnonneg : 0 ≤ cutX*z.im^6 := mul_nonneg cutX_pos.le (by positivity)
  rw [hz] at hlead
  have hr : 1 < (P z).re := by rw [hP]; nlinarith
  exact hr.trans_le (Complex.re_le_norm _)

end Erdos1976Origin
