module
public import UniCesaroPhaseBase
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Set Real
open scoped BigOperators Classical
set_option maxHeartbeats 500000

def separatedOn {ι:Type*}(S:Finset ι)(x:ι→ℝ)(h:ℝ):Prop:=
  ∀i∈S,∀j∈S,i≠j→h≤|x i-x j|

lemma separatedOn_subset {ι:Type*}{S T:Finset ι}{x:ι→ℝ}{h:ℝ}
    (hS:separatedOn S x h)(hT:T⊆S):separatedOn T x h:=
  fun i hi j hj hij=>hS i (hT hi) j (hT hj) hij

/-- Finite spacing bound using integer buckets, without a sorted grid or
an interval endpoint regularity assumption. -/
theorem separated_card_interval {ι:Type*}(S:Finset ι)(x:ι→ℝ)
    {h a b:ℝ}(hh:0<h)(hab:a≤b)(hs:separatedOn S x h)
    (hx:∀i∈S,a≤x i ∧ x i≤b):
    (S.card:ℝ)≤(b-a)/h+2:=by
  let L:ℤ:=⌊a/h⌋
  let U:ℤ:=⌊b/h⌋
  let F:ι→ℤ:=fun i=>⌊x i/h⌋
  have hLU:L≤U:=Int.floor_mono (div_le_div_of_nonneg_right hab hh.le)
  have hm:Set.MapsTo F (↑S:Set ι) (↑(Finset.Icc L U):Set ℤ):=by
    intro i hi
    have he:=hx i hi
    exact Finset.mem_Icc.mpr ⟨Int.floor_mono (div_le_div_of_nonneg_right he.1 hh.le),
      Int.floor_mono (div_le_div_of_nonneg_right he.2 hh.le)⟩
  have hinj:Set.InjOn F (↑S:Set ι):=by
    intro i hi j hj he
    by_contra hij
    have hsep:=hs i hi j hj hij
    have hi0:=Int.floor_le (x i/h)
    have hi1:=Int.lt_floor_add_one (x i/h)
    have hj0:=Int.floor_le (x j/h)
    have hj1:=Int.lt_floor_add_one (x j/h)
    change (⌊x i/h⌋:ℤ)=⌊x j/h⌋ at he
    rw [he] at hi0 hi1
    have hsmall:|x i/h-x j/h|<1:=abs_lt.mpr ⟨by linarith,by linarith⟩
    rw [←sub_div,abs_div,abs_of_pos hh,div_lt_iff₀ hh,one_mul] at hsmall
    exact (not_lt_of_ge hsep) hsmall
  have hcard:=Finset.card_le_card_of_injOn F hm hinj
  have hcast:(S.card:ℝ)≤((Finset.Icc L U).card:ℝ):=by exact_mod_cast hcard
  have hc:((Finset.Icc L U).card:ℝ)=(U:ℝ)+1-(L:ℝ):=by
    exact_mod_cast Int.card_Icc_of_le L U (show L≤U+1 by omega)
  have hL:=Int.lt_floor_add_one (a/h)
  have hU:=Int.floor_le (b/h)
  dsimp [L,U] at hc
  rw [hc] at hcast
  rw [sub_div]
  linarith

lemma separated_card_ball {ι:Type*}(S:Finset ι)(x:ι→ℝ)
    {h c r:ℝ}(hh:0<h)(hr:0≤r)(hs:separatedOn S x h)
    (hx:∀i∈S,|x i-c|≤r):
    (S.card:ℝ)≤2*r/h+2:=by
  have hb:=separated_card_interval S x hh (show c-r≤c+r by linarith)
    hs (fun i hi=>by
      have h:=abs_le.mp (hx i hi)
      constructor <;> linarith [h.1,h.2])
  convert hb using 1 <;> ring

/-- The actual wrapped full-circle grid satisfies the abstract spacing
premise for every finite restriction. -/
lemma circleGrid_spacing {M:ℕ}(hM:0<M)(θ:ℝ)(S:Finset (Fin (2*M))):
    separatedOn S (fun i=>wrapAngle (θ-circleAngle i)) (Real.pi/(M:ℝ)):=
  fun i hi j hj h=>wrapped_grid_separated hM θ i j h

#print axioms separated_card_interval
end Erdos1991Cesaro.Uniform
