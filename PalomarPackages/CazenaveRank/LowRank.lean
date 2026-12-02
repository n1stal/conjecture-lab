module

public import GraphCharge
@[expose] public section

namespace CazenaveRank
open Finset SimpleGraph
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem randic_ge_one (hpos : ∀ v : V,0<G.degree v) (hn : 2≤Fintype.card V) :
    1≤randic G := by
  let n := Fintype.card V
  let D := n-1
  let H := Real.sqrt (D:ℝ)
  have hd : 0<D := by dsimp [D,n]; omega
  have hdeg : ∀ v,G.degree v≤D := fun v=>Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have hh : 0<H := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hnR : (2:ℝ)≤n := by exact_mod_cast hn
  have he : (D:ℝ)=(n:ℝ)-1 := by dsimp [D]; rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
  have hs : H^2=(n:ℝ)-1 := by dsimp [H]; rw [Real.sq_sqrt (by positivity),he]
  have hr : ∀ v,1/H≤row G v := by
    intro v
    exact (div_le_div_of_nonneg_right (root_ge_one G hpos v) hh.le).trans
      (row_lower G hpos hd hdeg v)
  have hsum := sum_le_sum (s:=(univ : Finset V)) (fun v _=>hr v)
  rw [sum_const,nsmul_eq_mul,card_univ] at hsum
  change (n:ℝ)*(1/H) ≤ _ at hsum
  have hnh : 2*H≤(n:ℝ) := by nlinarith [sq_nonneg (H-1)]
  have hratio : 2≤(n:ℝ)*(1/H) := by
    rw [mul_one_div]
    exact (le_div_iff₀ hh).2 hnh
  unfold randic
  linarith only [hsum,hratio]

theorem low_rank_bound (hpos : ∀ v : V,0<G.degree v) (hn : 2≤Fintype.card V)
    (r : ℕ) (hr : r≤2) :
    3/2*Real.sqrt (r:ℝ)+1-3/2*Real.sqrt 2≤randic G := by
  have hs : Real.sqrt (r:ℝ)≤Real.sqrt 2 := Real.sqrt_le_sqrt (by exact_mod_cast hr)
  have ho := randic_ge_one G hpos hn
  linarith
end CazenaveRank
#print axioms CazenaveRank.low_rank_bound
