module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CazenaveRank

/-- Two-variable AM–GM with the geometric mean written without a division. -/
theorem amgm_two (A B H : ℝ) (hH : 0 < H) (hAH : H ≤ A) (hB : 0 < B) :
    Real.sqrt (2*A*H-H^2) ≤ (A-H/2)*B + H/(2*B) := by
  let x := (A-H/2)*B
  let y := H/(2*B)
  have hx : 0 ≤ x := by dsimp [x]; exact mul_nonneg (by linarith) hB.le
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hxy : 4*x*y = 2*A*H-H^2 := by
    dsimp [x,y]
    field_simp
    ring
  have hs : 0 ≤ 2*A*H-H^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hAH) hH.le]
  have he : (Real.sqrt (2*A*H-H^2))^2 = 2*A*H-H^2 := Real.sq_sqrt hs
  have hsum : 0 ≤ x+y := add_nonneg hx hy
  have hsq : (Real.sqrt (2*A*H-H^2))^2 ≤ (x+y)^2 := by
    rw [he, ← hxy]
    nlinarith [sq_nonneg (x-y)]
  have hh := Real.sqrt_nonneg (2*A*H-H^2)
  have h : Real.sqrt (2*A*H-H^2) ≤ x+y := by nlinarith
  exact h

/-- The monotonicity needed to use integer lower approximations of inverse square roots. -/
theorem radicand_mono (A H a h : ℝ)
    (_ha : 0 ≤ a) (hh : 0 ≤ h) (hah : h ≤ a) (hHA : H ≤ A)
    (haA : a ≤ A) (hhH : h ≤ H) :
    2*a*h-h^2 ≤ 2*A*H-H^2 := by
  have h₁ : 2*a*h-h^2 ≤ 2*A*h-h^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr haA) hh]
  have h₂ : 2*A*h-h^2 ≤ 2*A*H-H^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hhH) (show 0≤2*A-H-h by linarith)]
  exact h₁.trans h₂

/-- For ranks at least 271, an elementary cubic bound replaces cube roots. -/
theorem large_pair (x y s H : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : 0 < s)
    (hs2 : 271 ≤ s^2) (hH : 2/(3*s) ≤ H) :
    3/s ≤ 1/(x*y) + ((x-1/x)+(y-1/y))*H/2 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxs : 1/x ≤ 1 := by
    apply (div_le_iff₀ hx0).mpr
    linarith
  have hys : 1/y ≤ 1 := by
    apply (div_le_iff₀ hy0).mpr
    linarith
  have h1 : (x-1)+(y-1) ≤ (x-1/x)+(y-1/y) := by linarith
  have h2 : 0 ≤ (x-1)+(y-1) := by linarith
  have hh : ((x-1)+(y-1))*(2/(3*s))/2 ≤ ((x-1/x)+(y-1/y))*H/2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul h1 hH (by positivity) (h2.trans h1)
  have hbig : 1331/81 ≤ s := by
    by_contra! h
    have hmul := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 1331/81+s by positivity)
    nlinarith
  have hmain : x*y*(11-x-y) ≤ 3*s := by
    by_cases h : 11 ≤ x+y
    · have hn : 11-x-y ≤ 0 := by linarith
      have hp := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx0.le hy0.le) hn
      linarith
    · have hsquare : x*y ≤ (x+y)^2/4 := by nlinarith [sq_nonneg (x-y)]
      have hnon : 0 ≤ 11-x-y := by linarith
      have hu := mul_le_mul_of_nonneg_right hsquare hnon
      have hcubic : (x+y)^2*(11-x-y)/4 ≤ 1331/27 := by
        have hpos : 0 ≤ 3*(x+y)+11 := by linarith
        have hprod := mul_nonneg (sq_nonneg (3*(x+y)-22)) hpos
        nlinarith
      have heq : (x+y)^2/4*(11-x-y) = (x+y)^2*(11-x-y)/4 := by ring
      rw [heq] at hu
      linarith
  have hgoal : 3/s ≤ 1/(x*y)+((x-1)+(y-1))*(2/(3*s))/2 := by
    have hp : 0 < x*y*s := by positivity
    apply (le_of_mul_le_mul_right ?_ hp)
    field_simp
    nlinarith
  linarith
/-- A rational certificate of a uniform lower bound on the scalar cubic. -/
theorem cubic_bound (z t h c : ℝ)
    (hz : 1 ≤ z) (hz25 : z ≤ 25) (ht : 0 ≤ t) (ht25 : t ≤ 25)
    (hh : 0 ≤ h) (hc : c ≤ 2*h*t)
    (hcert : 25 * |3*h*t^2-2*c*t-h| ≤ h*t^3-c*t^2-h*t+1) :
    c ≤ 1/z^2 + (z-1/z)*h := by
  have hz0 : 0 < z := by linarith
  let d := 3*h*t^2-2*c*t-h
  let p := h*t^3-c*t^2-h*t+1
  have habs : |z-t| ≤ 25 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hlin : -(25*|d|) ≤ d*(z-t) := by
    have h₁ : |d*(z-t)| ≤ |d| * 25 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    have h₂ := neg_abs_le (d*(z-t))
    linarith
  have hquad : 0 ≤ (z-t)^2*(h*z+2*h*t-c) := by
    apply mul_nonneg (sq_nonneg _)
    have hp : 0 ≤ h*z := mul_nonneg hh hz0.le
    linarith
  have heq : h*z^3-c*z^2-h*z+1 =
      (z-t)^2*(h*z+2*h*t-c)+d*(z-t)+p := by dsimp [d,p];ring
  have hp : 0 ≤ h*z^3-c*z^2-h*z+1 := by
    rw [heq]
    change 25*|d| ≤ p at hcert
    linarith
  apply le_of_mul_le_mul_right ?_ (show 0 < z^2 by positivity)
  field_simp
  nlinarith

/-- Symmetrizing the pair reduces two positive degree roots to one. -/
theorem symm_pair (x y h z : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hh : 0 ≤ h) (hz : 0 < z) (hxy : z^2=x*y) :
    1/z^2 + (z-1/z)*h ≤ 1/(x*y)+((x-1/x)+(y-1/y))*h/2 := by
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := by linarith
  have hprod : 1 ≤ x*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hs : 2*z ≤ x+y := by nlinarith [sq_nonneg (x-y)]
  have hcoef : 0 ≤ 1-1/(x*y) := by
    have hl : 1/(x*y) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simpa using hprod)
    linarith
  have hm := mul_le_mul_of_nonneg_right hs hcoef
  have he₁ : (x+y)*(1-1/(x*y)) = (x-1/x)+(y-1/y) := by
    field_simp
    ring
  have he₂ : 2*z*(1-1/(x*y))=2*(z-1/z) := by
    rw [← hxy]
    field_simp
  rw [he₁,he₂] at hm
  have hg := mul_le_mul_of_nonneg_right hm hh
  rw [hxy]
  linarith
/-- A uniform cubic inequality for z ≥ 1; the rational constant is strict. -/
theorem cubic_universal (z : ℝ) (hz : 1 ≤ z) :
    0 ≤ z^3-(13/4)*z^2-z+22/3 := by
  have h₁ := mul_nonneg (sq_nonneg (z-7/3)) (show 0 ≤ z+17/12-1 by linarith)
  have h₂ := sq_nonneg (z-7/3+1/12)
  nlinarith

/-- Include the uncovered vertices: all orders ≥ 55 now close analytically,
    without a large-rank certificate. -/
theorem large_order_scalar (r n h s z : ℝ) (hr : 0 < r) (hs : s^2=r)
    (hh : h^2=n-1) (hz : 1 ≤ z) (hpos : 22/3 ≤ h) :
    3*s ≤ r*(1/z^2+(z-1/z)/h)+(n-r)/h := by
  have hp : 0 < h*z^2 := by
    have hhpos : 0 < h := by linarith
    have hzpos : 0 < z := by linarith
    positivity
  have hpoly : 0 ≤ h+z^3-(13/4)*z^2-z := by
    have := cubic_universal z hz
    linarith
  have h₁ := mul_nonneg hr.le hpoly
  have h₂ := mul_nonneg (sq_nonneg z) (sq_nonneg (h-(3/2)*s))
  have h₃ := sq_nonneg z
  apply le_of_mul_le_mul_right ?_ hp
  have hn : n = h^2+1 := by linarith
  rw [hn,← hs]
  rw [← hs] at h₁
  field_simp
  nlinarith only [h₁,h₂,h₃]
end CazenaveRank
#print axioms CazenaveRank.amgm_two
#print axioms CazenaveRank.radicand_mono

#print axioms CazenaveRank.large_pair

#print axioms CazenaveRank.cubic_bound
#print axioms CazenaveRank.symm_pair

#print axioms CazenaveRank.cubic_universal
#print axioms CazenaveRank.large_order_scalar

