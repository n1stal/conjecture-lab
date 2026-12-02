module

public import RealBase
@[expose] public section

namespace CazenaveRank.PolyCert

set_option maxHeartbeats 50000 in
theorem cast_cubic (A X B : ℕ)
    (ht : X≤25*S) (hc : 2*A*X≥B*S)
    (hpq : let a : ℤ := A
           let x : ℤ := X
           let m : ℤ := B
           let p := a*x^3-m*x^2*S-a*x*S^2+(K:ℤ)*S^3
           let q := 3*a*x^2-2*m*x*S-a*S^2
           25*(S:ℤ)*q≤p ∧ -25*(S:ℤ)*q≤p) :
    let t : ℝ := (X:ℝ)/(S:ℝ)
    let h : ℝ := (A:ℝ)/(K:ℝ)
    let c : ℝ := (B:ℝ)/(K:ℝ)
    0≤t ∧ t≤25 ∧ 0≤h ∧ c≤2*h*t ∧
      25*|3*h*t^2-2*c*t-h| ≤ h*t^3-c*t^2-h*t+1 := by
  dsimp only at hpq ⊢
  have ht' : (X:ℝ)≤25*(S:ℝ) := by exact_mod_cast ht
  have hc' : 2*(A:ℝ)*(X:ℝ)≥(B:ℝ)*(S:ℝ) := by exact_mod_cast hc
  have hq₁ :
      25*(S:ℝ)*(3*(A:ℝ)*(X:ℝ)^2-2*(B:ℝ)*(X:ℝ)*(S:ℝ)-(A:ℝ)*(S:ℝ)^2) ≤
      (A:ℝ)*(X:ℝ)^3-(B:ℝ)*(X:ℝ)^2*(S:ℝ)-(A:ℝ)*(X:ℝ)*(S:ℝ)^2+(K:ℝ)*(S:ℝ)^3 := by
    have hp := (Int.cast_le (R:=ℝ)).mpr hpq.1
    push_cast at hp
    exact hp
  have hq₂ :
      -25*(S:ℝ)*(3*(A:ℝ)*(X:ℝ)^2-2*(B:ℝ)*(X:ℝ)*(S:ℝ)-(A:ℝ)*(S:ℝ)^2) ≤
      (A:ℝ)*(X:ℝ)^3-(B:ℝ)*(X:ℝ)^2*(S:ℝ)-(A:ℝ)*(X:ℝ)*(S:ℝ)^2+(K:ℝ)*(S:ℝ)^3 := by
    have hp := (Int.cast_le (R:=ℝ)).mpr hpq.2
    push_cast at hp
    exact hp
  refine ⟨by positivity,?_,by positivity,?_,?_⟩
  · exact (div_le_iff₀ (show 0<(S:ℝ) by norm_num [S])).2 ht'
  · norm_num [S,K] at hc' ⊢; nlinarith only [hc']
  · have he : (25:ℝ)*|3*((A:ℝ)/(K:ℝ))*((X:ℝ)/(S:ℝ))^2-2*((B:ℝ)/(K:ℝ))*((X:ℝ)/(S:ℝ))-(A:ℝ)/(K:ℝ)| =
        |25*(3*((A:ℝ)/(K:ℝ))*((X:ℝ)/(S:ℝ))^2-2*((B:ℝ)/(K:ℝ))*((X:ℝ)/(S:ℝ))-(A:ℝ)/(K:ℝ))| := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤25)]
    rw [he,abs_le]
    norm_num [S,K] at hq₁ hq₂ ⊢
    constructor <;> nlinarith only [hq₁,hq₂]

theorem cubic_row (D : ℕ) (h1 : 1≤D) (h2 : D≤54) :
    0≤t D ∧ t D≤25 ∧ 0≤h D ∧ c D≤2*h D*t D ∧
      25*|3*h D*(t D)^2-2*c D*t D-h D| ≤
      h D*(t D)^3-c D*(t D)^2-h D*t D+1 := by
  obtain ⟨_,ht,hc,hpq,_,_⟩ := row_parts D h1 h2
  exact cast_cubic lower[D]! root[D]! bound[D]! ht hc hpq

theorem scalar_lb (D : ℕ) (h1 : 1≤D) (h2 : D≤54) (z : ℝ)
    (hz : 1≤z) (hz25 : z≤25) :
    c D ≤ 1/z^2+(z-1/z)*h D := by
  obtain ⟨ht,ht25,hh,hc,hp⟩ := cubic_row D h1 h2
  exact cubic_bound z (t D) (h D) (c D) hz hz25 ht ht25 hh hc hp

end CazenaveRank.PolyCert
#print axioms CazenaveRank.PolyCert.scalar_lb
