module
public import ESSWeightedLYM
public import ESSPrescribedPointBase

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974 WeightedLYM
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 500000

/-- Exact finite partition by cardinality for an arbitrary event. -/
theorem orlicz_event_rank_partition (P:Finset ℕ) (E:Finset ℕ→Prop):
    (∑k∈range (P.card+1),eventProb P reciprocalBernoulli (fun S=>S.card=k∧E S))=
      eventProb P reciprocalBernoulli E:=by
  unfold eventProb sampleAvg
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  congr 1
  have hk:S.card∈range (P.card+1):=Finset.mem_range.mpr
    (Nat.lt_succ_iff.mpr (Finset.card_le_card (Finset.mem_powerset.mp hS)))
  rw [Finset.sum_eq_single S.card]
  · simp
  · intro k hk hne
    exact eventIndicator_neg (fun h=>hne h.1.symm)
  · exact fun hn=>False.elim (hn hk)

theorem orlicz_rank_factor {P:Finset ℕ}(hP:∀p∈P,p.Prime)
    {k:ℕ}(hk:k≤P.card) (E:Finset ℕ→Prop):
    pointMass P k*layerHit P (fun p=>(p:ℝ)⁻¹) k E=
      eventProb P reciprocalBernoulli (fun S=>S.card=k∧E S):=by
  let w:ℕ→ℝ:=fun p=>(p:ℝ)⁻¹
  have hw:∀p∈P,0<w p:=by
    intro p hp
    dsimp [w]
    exact inv_pos.mpr (by exact_mod_cast (hP p hp).pos)
  have hT:0<layerTotal P w k:=layerTotal_pos hw hk
  have he:layerTotal P w k=elemWeight P k:=rfl
  have hZ:0<primeEulerProduct P:=by
    unfold primeEulerProduct
    exact Finset.prod_pos (fun _ _=>by positivity)
  have hn:=ess_weighted_count hP k
  change primeEulerProduct P*pointMass P k=elemWeight P k at hn
  have hm:layerMass P w k (fun S=>eventIndicator (E S))=
      primeEulerProduct P*eventProb P reciprocalBernoulli (fun S=>S.card=k∧E S):=by
    rw [ess_weighted_event hP]
    unfold layerMass subsetWeight
    rw [Finset.sum_filter]
    let f:Finset ℕ→ℝ:=fun S=>if S.card=k∧E S then ∏p∈S,(p:ℝ)⁻¹ else 0
    have hsub:P.powersetCard k⊆P.powerset:=by
      intro S hS
      exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1
    calc
      _=∑S∈P.powersetCard k,f S:=by
        apply Finset.sum_congr rfl
        intro S hS
        have hc: S.card=k:=(Finset.mem_powersetCard.mp hS).2
        by_cases h:E S <;> simp [f,h,hc,w]
      _=∑S∈P.powerset,f S:=by
        apply Finset.sum_subset hsub
        intro S hs hn
        have hc: S.card≠k:=fun he=>hn (Finset.mem_powersetCard.mpr
          ⟨Finset.mem_powerset.mp hs,he⟩)
        simp [f,hc]
      _=_:=by
        apply Finset.sum_congr rfl
        intro S _
        by_cases h:S.card=k∧E S <;> simp [f,h]
  change pointMass P k*(layerMass P w k (fun S=>eventIndicator (E S))/layerTotal P w k)=_
  rw [hm,he,←hn]
  have hpm:0<pointMass P k:=by
    have hh:0<primeEulerProduct P*pointMass P k:=by rw [hn,←he];exact hT
    exact pos_of_mul_pos_right hh hZ.le
  field_simp [hpm.ne',hZ.ne'] <;> ring

theorem orlicz_tail_partition (P:Finset ℕ) (k:ℕ):
    (∑l∈(range (P.card+1)).filter (fun l=>k≤l),pointMass P l)=
      eventProb P reciprocalBernoulli (fun S=>k≤S.card):=by
  rw [pointMass_sum]
  unfold eventProb
  apply sampleAvg_congr
  intro S hS
  have hk:S.card∈range (P.card+1):=Finset.mem_range.mpr
    (Nat.lt_succ_iff.mpr (Finset.card_le_card hS))
  have he:S.card∈(range (P.card+1)).filter (fun l=>k≤l)↔k≤S.card:=by
    simp [hk]
  change eventIndicator (S.card∈(range (P.card+1)).filter (fun l=>k≤l))=eventIndicator (k≤S.card)
  rw [he]

theorem orlicz_layer_rank_prob {P:Finset ℕ}(hP:∀p∈P,p.Prime)
    (E:Finset ℕ→Prop):
    (∑k∈range (P.card+1),pointMass P k*layerHit P (fun p=>(p:ℝ)⁻¹) k E)=
      eventProb P reciprocalBernoulli E:=by
  calc
    _=∑k∈range (P.card+1),eventProb P reciprocalBernoulli (fun S=>S.card=k∧E S):=
      Finset.sum_congr rfl (fun k hk=>orlicz_rank_factor hP
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) E)
    _=_:=orlicz_event_rank_partition P E

/-- Exact weighted shadow-tail bound for the real finite prime
Bernoulli distribution, rather than a combinatorial proxy measure. -/
theorem orlicz_prime_shadow_tail {P:Finset ℕ}(hP:∀p∈P,p.Prime)
    (F:Finset (Finset ℕ)) (hF:weightedAntichain F):
    (∑k∈range (P.card+1),layerHit P (fun p=>(p:ℝ)⁻¹) k (fun S=>S∈F)*
        eventProb P reciprocalBernoulli (fun S=>k≤S.card))≤
      eventProb P reciprocalBernoulli (upperShadow F):=by
  have hw:∀p∈P,0<(p:ℝ)⁻¹:=by
    intro p hp
    exact inv_pos.mpr (by exact_mod_cast (hP p hp).pos)
  have h:=weighted_shadow_tail P (fun p=>(p:ℝ)⁻¹) hw F hF
    (pointMass P) (pointMass_nonneg P)
  simp_rw [orlicz_tail_partition] at h
  rw [orlicz_layer_rank_prob hP] at h
  exact h

/-- Exact LYM-normalized sum bound for prime layers. -/
theorem orlicz_prime_lym {P:Finset ℕ}(hP:∀p∈P,p.Prime)
    (F:Finset (Finset ℕ)) (hF:weightedAntichain F):
    (∑k∈range (P.card+1),layerHit P (fun p=>(p:ℝ)⁻¹) k (fun S=>S∈F))≤1:=by
  apply weighted_lym P _ _ F hF
  intro p hp
  exact inv_pos.mpr (by exact_mod_cast (hP p hp).pos)

#print axioms orlicz_rank_factor
#print axioms orlicz_prime_shadow_tail
end
end ESS1967
