module
public import ESSOrliczFiniteBridge
public import ESSOrliczLocalHigh

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974 WeightedLYM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000

/-- Exact finite parametric shadow inequality. The same offset r can be
used on every old-prefix fiber before averaging and optimizing. -/
theorem orlicz_finite_shadow_param {T r:ℕ}{P:Finset ℕ}
    (hT:100≤T) (hP:∀p∈P,p.Prime∧T<p)
    (hr:8≤r) (F:Finset (Finset ℕ)) (hF:weightedAntichain F):
    Real.sqrt (harmMass P)*eventProb P reciprocalBernoulli (fun S=>S∈F)≤
      16*((r:ℝ)+3)*eventProb P reciprocalBernoulli (upperShadow F)+
        Real.exp (-((r:ℝ)^2/16)):=by
  let h:=harmMass P
  let u:=Real.sqrt h
  let C:ℝ:=16*((r:ℝ)+3)
  let E:ℝ:=Real.exp (-((r:ℝ)^2/16))
  let w:ℕ→ℝ:=fun p=>(p:ℝ)⁻¹
  let α:ℕ→ℝ:=fun k=>layerHit P w k (fun S=>S∈F)
  let tail:ℕ→ℝ:=fun k=>eventProb P reciprocalBernoulli (fun S=>k≤S.card)
  have hC:0≤C:=by positivity
  have hE:0≤E:=by positivity
  have hw:∀p∈P,0<w p:=by
    intro p hp
    exact inv_pos.mpr (by exact_mod_cast (hP p hp).1.pos)
  have hprime:∀p∈P,p.Prime:=fun p hp=>(hP p hp).1
  have hsub:eventProb P reciprocalBernoulli (fun S=>S∈F)≤
      eventProb P reciprocalBernoulli (upperShadow F):=
    eventProb_mono (fun p _=>reciprocalBernoulli_bounds p)
      (fun S _ hS=>⟨S,hS,subset_rfl⟩)
  by_cases hlarge:C^2≤h
  · have hlarge':(16*((r:ℝ)+3))^2≤harmMass P:=hlarge
    have hpoint (k:ℕ):u*pointMass P k≤C*tail k+E:=by
      by_cases hk:(k:ℝ)≤h+(r:ℝ)*u
      · have low:=orlicz_low_point_tail hT hP (show 4≤r by omega) hlarge' hk
        have ht:0≤tail k:=eventProb_nonneg (fun p _=>reciprocalBernoulli_bounds p) _
        change u*pointMass P k≤8*((r:ℝ)+3)*tail k at low
        dsimp [C]
        have hh:=mul_nonneg (show 0≤(r:ℝ)+3 by positivity) ht
        nlinarith only [low,hh,hE]
      · have hi:=orlicz_high_point_gaussian hprime hr hlarge' (lt_of_not_ge hk)
        have ht:0≤tail k:=eventProb_nonneg (fun p _=>reciprocalBernoulli_bounds p) _
        exact hi.trans (le_add_of_nonneg_left (mul_nonneg hC ht))
    have hmass:=orlicz_layer_rank_prob hprime (fun S=>S∈F)
    have hMassEq:(∑k∈range (P.card+1),pointMass P k*α k)=
        eventProb P reciprocalBernoulli (fun S=>S∈F):=hmass
    have htail:(∑k∈range (P.card+1),α k*tail k)≤
        eventProb P reciprocalBernoulli (upperShadow F):=orlicz_prime_shadow_tail hprime F hF
    have hlym:(∑k∈range (P.card+1),α k)≤1:=orlicz_prime_lym hprime F hF
    change u*eventProb P reciprocalBernoulli (fun S=>S∈F)≤_
    rw [←hMassEq]
    calc
      _=∑k∈range (P.card+1),α k*(u*pointMass P k):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _≤∑k∈range (P.card+1),α k*(C*tail k+E):=by
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (hpoint k)
          (layerHit_nonneg hw (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _)
      _=C*(∑k∈range (P.card+1),α k*tail k)+E*(∑k∈range (P.card+1),α k):=by
        rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _≤C*eventProb P reciprocalBernoulli (upperShadow F)+E*1:=
        add_le_add (mul_le_mul_of_nonneg_left htail hC) (mul_le_mul_of_nonneg_left hlym hE)
      _=_:=by ring
  · have hu:u≤C:=by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨hC,le_of_lt (lt_of_not_ge hlarge)⟩
    have hp:0≤eventProb P reciprocalBernoulli (fun S=>S∈F):=
      eventProb_nonneg (fun p _=>reciprocalBernoulli_bounds p) _
    calc
      _≤C*eventProb P reciprocalBernoulli (fun S=>S∈F):=mul_le_mul_of_nonneg_right hu hp
      _≤C*eventProb P reciprocalBernoulli (upperShadow F):=mul_le_mul_of_nonneg_left hsub hC
      _≤_:=le_add_of_nonneg_right hE

#print axioms orlicz_finite_shadow_param
end
end ESS1967
