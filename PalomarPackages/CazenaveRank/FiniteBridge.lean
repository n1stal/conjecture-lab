module

public import GraphCharge
public import RealCert2

@[expose] public section

namespace CazenaveRank
open PolyCert Finset Matrix SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem pair_lb (hpos : ∀ v : V, 0 < G.degree v) (D : ℕ)
    (hD : 1≤D) (h54 : D≤54) (hdeg : ∀ v, G.degree v≤D)
    (u v : V) : c D ≤ pairCharge G D u v := by
  let x := root G u
  let y := root G v
  let Z := Real.sqrt (x*y)
  let H := Real.sqrt (D:ℝ)
  have hx : 1≤x := root_ge_one G hpos u
  have hy : 1≤y := root_ge_one G hpos v
  have hxH : x≤H := Real.sqrt_le_sqrt (by exact_mod_cast hdeg u)
  have hyH : y≤H := Real.sqrt_le_sqrt (by exact_mod_cast hdeg v)
  have hH : H≤25 := by
    dsimp [H]
    have hd : (D:ℝ)≤54 := by exact_mod_cast h54
    exact (Real.sqrt_le_iff).2 ⟨by norm_num,by linarith⟩
  have hp : 1≤x*y := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  have hz : 1≤Z := by
    dsimp [Z]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hp
  have hzp : 0<Z := by linarith
  have hs : Z^2=x*y := Real.sq_sqrt (by linarith)
  have hz25 : Z≤25 := by
    have hh : x*y≤25^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr (show x≤25 by linarith)) (show 0≤y by linarith)]
    nlinarith
  have hb := scalar_lb D hD h54 Z hz hz25
  have hinv : h D≤1/H := inv_sqrt_lb D hD h54
  have hco : 0≤Z-1/Z := by
    have hi : 1/Z≤1 := (div_le_iff₀ hzp).2 (by simpa using hz)
    linarith
  have hstep := mul_le_mul_of_nonneg_left hinv hco
  have hm := symm_pair x y (1/H) Z hx hy (by positivity) hzp hs
  have he : pairCharge G D u v = 1/(x*y)+((x-1/x)+(y-1/y))*(1/H)/2 := by
    dsimp [pairCharge,weight,x,y,H]
    ring
  rw [he]
  linarith

end CazenaveRank
