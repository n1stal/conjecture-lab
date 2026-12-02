module

public import FiniteBridge

@[expose] public section

namespace CazenaveRank
set_option linter.unusedSectionVars false
open PolyCert Finset Matrix SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem hub_scalar (D : ℕ) (h1 : 1≤D) (h54 : D≤54) :
    b D ≤ ((D:ℝ)-1)/(2*(D:ℝ)) + 1/Real.sqrt (D:ℝ) := by
  have H := (row_parts D h1 h54).2.2.2.2.1
  have hdm : ((D-1:ℕ):ℝ) = (D:ℝ)-1 := by rw [Nat.cast_sub h1, Nat.cast_one]
  have HR : 2*(D:ℝ)*(hub[D]! : ℝ)≤((D-1:ℕ):ℝ)*(K:ℝ)+2*(D:ℝ)*(lower[D]! : ℝ) := by exact_mod_cast H
  rw [hdm] at HR
  have hD : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hK : 0<(K:ℝ) := by norm_num [K]
  have hh := inv_sqrt_lb D h1 h54
  have hs : b D ≤ ((D:ℝ)-1)/(2*(D:ℝ)) + h D := by
    unfold b h
    field_simp [ne_of_gt hD, ne_of_gt hK]
    nlinarith only [HR]
  linarith

theorem hub_pair_left (hpos : ∀ v : V, 0<G.degree v) (D : ℕ)
    (h1 : 1≤D) (h54 : D≤54) (u v : V) (hu : G.degree u=D) :
    b D≤pairCharge G D u v := by
  let H := Real.sqrt (D:ℝ)
  let y := root G v
  have hp : 0<H := Real.sqrt_pos.2 (by exact_mod_cast (show 0<D by omega))
  have hy : 0<y := root_pos G hpos v
  have hH : H^2=(D:ℝ) := Real.sq_sqrt (by positivity)
  have hx : root G u=H := by unfold root H; rw [hu]
  have ha : 2≤y+1/y := by
    have he : (y+1/y)*y=y^2+1 := by field_simp
    have hh := sq_nonneg (y-1)
    apply (le_of_mul_le_mul_right ?_ hy)
    rw [he]
    nlinarith
  have hm := mul_le_mul_of_nonneg_right ha (show 0≤1/(2*H) by positivity)
  have he : pairCharge G D u v = ((D:ℝ)-1)/(2*(D:ℝ)) + (y+1/y)/(2*H) := by
    unfold pairCharge weight
    rw [hx]
    change 1/(H*y)+((H-1/H)+(y-1/y))/(2*H)=_
    rw [←hH]
    field_simp [ne_of_gt hp,ne_of_gt hy]
    ring
  rw [he]
  have hstep : 1/H≤(y+1/y)/(2*H) := by
    apply (le_div_iff₀ (show 0<2*H by positivity)).2
    have e : 1/H*(2*H)=2 := by field_simp
    rwa [e]
  have hb := hub_scalar D h1 h54
  change b D≤((D:ℝ)-1)/(2*(D:ℝ))+1/H at hb
  linarith

theorem pair_symm (D : ℕ) (u v : V) : pairCharge G D u v=pairCharge G D v u := by
  unfold pairCharge weight
  ring

end CazenaveRank

