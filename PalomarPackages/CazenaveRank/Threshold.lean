module

public import RealBase
@[expose] public section

namespace CazenaveRank
open PolyCert
theorem threshold_lb (r : ℕ) (hr2 : 2≤r) (hr54 : r≤54) :
    3*Real.sqrt (r:ℝ)+2-3*Real.sqrt 2 ≤ (threshold r:ℝ)/(K:ℝ) := by
  have H := upOK r hr54
  have H' : (upper[r]! : ℝ)^2 ≥ (K:ℝ)^2*(r:ℝ) := by exact_mod_cast H
  have hs := Real.sq_sqrt (show 0≤(r:ℝ) by positivity)
  have hn := Real.sqrt_nonneg (r:ℝ)
  have hK : 0<(K:ℝ) := by norm_num [K]
  have hu : Real.sqrt (r:ℝ) ≤ (upper[r]! : ℝ)/(K:ℝ) := by
    apply (le_div_iff₀ hK).2
    have hp : (Real.sqrt (r:ℝ)*(K:ℝ))^2=(K:ℝ)^2*(r:ℝ) := by rw [mul_pow,hs]; ring
    have hp' : 0≤Real.sqrt (r:ℝ)*(K:ℝ) := by positivity
    have hu' : 0≤(upper[r]! : ℝ) := by positivity
    nlinarith
  have h2 := Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)
  have h2n := Real.sqrt_nonneg (2:ℝ)
  have h2l : (141421:ℝ)/(K:ℝ)≤Real.sqrt 2 := by
    generalize Real.sqrt (2:ℝ)=s at h2 h2n ⊢
    norm_num [K] at ⊢
    nlinarith only [h2,h2n]
  have hrR : (2:ℝ)≤r := by exact_mod_cast hr2
  have hl : Real.sqrt 2≤Real.sqrt (r:ℝ) := Real.sqrt_le_sqrt hrR
  have ha : 3*141421 ≤ 3*upper[r]!+2*K := by
    have hp : (141421:ℝ)≤(upper[r]! : ℝ) := by
      have hq : (141421:ℝ)/(K:ℝ) ≤ (upper[r]! : ℝ)/(K:ℝ) := h2l.trans (hl.trans hu)
      exact (div_le_div_iff_of_pos_right hK).mp hq
    have hpN : 141421≤upper[r]! := by exact_mod_cast hp
    omega
  unfold threshold
  rw [Nat.cast_sub ha]
  push_cast
  norm_num [K] at *
  linarith
end CazenaveRank


