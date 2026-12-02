module

public import RealBase
@[expose] public section

namespace CazenaveRank.PolyCert

theorem base_cast (r n D : ℕ) :
    (base r n D:ℝ)/(K:ℝ)=(r:ℝ)*c D+((n-r:ℕ):ℝ)*h D := by
  unfold base c h
  push_cast
  ring

theorem gain_cast (r n D : ℕ) (h1 : 1≤D) (h54 : D≤54) :
    (gain r n D:ℝ)/(K:ℝ) =
      if n=r then 2*(b D-c D) else min (2*(b D-c D)) (1-h D) := by
  have hbc := (row_parts D h1 h54).2.2.2.2.2
  have hk : 0<(K:ℝ) := by norm_num [K]
  have hi := inv_sqrt_lb D h1 h54
  have hs : 1≤Real.sqrt (D:ℝ) := by
    rw [←Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast h1)
  have hh : h D≤1 := hi.trans ((div_le_iff₀ (by linarith : 0<Real.sqrt (D:ℝ))).2 (by simpa using hs))
  have hL : lower[D]!≤K := by
    have hl : (lower[D]! : ℝ)≤(K:ℝ) := by simpa [h] using (div_le_iff₀ hk).mp hh
    exact_mod_cast hl
  have hcast : ((2*(hub[D]!-bound[D]!):ℕ):ℝ)/(K:ℝ)=2*(b D-c D) := by
    unfold b c
    push_cast [Nat.cast_sub hbc]
    ring
  have hcast' : ((K-lower[D]!:ℕ):ℝ)/(K:ℝ)=1-h D := by
    unfold h
    rw [Nat.cast_sub hL]
    field_simp [hk.ne']
  unfold gain
  split_ifs with hr
  · exact hcast
  · rw [Nat.cast_min]
    generalize (↑(2 * (hub[D]! - bound[D]!)) : ℝ) = x at hcast ⊢
    generalize (↑(K - lower[D]!) : ℝ) = y at hcast' ⊢
    rw [←hcast,←hcast']
    by_cases hxy : x≤y
    · rw [min_eq_left hxy,min_eq_left (div_le_div_of_nonneg_right hxy hk.le)]
    · have hyx : y≤x := le_of_not_ge hxy
      rw [min_eq_right hyx,min_eq_right (div_le_div_of_nonneg_right hyx hk.le)]
end CazenaveRank.PolyCert
