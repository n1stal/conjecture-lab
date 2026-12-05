module
public import ESSUniversalPrefixRatio
public import ESSPrescribedPointBase
public import ESSBernoulliSplit

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 450000

theorem ess_universal_probShift {T k M:ℕ} {C:Finset ℕ}
    (hT:100≤T) (hC:∀p∈C,p.Prime∧T<p) (hh:1024≤harmMass C)
    (hklo:harmMass C+(M:ℝ)≤(k:ℝ))
    (hkhi:(k:ℝ)≤(1+1/(2*((M:ℝ)+1)))*(harmMass C-3/(T:ℝ)))
    {a:ℕ} (ha:a≤M) :
    pointMass C k≤pointMass C (k-a) ∧
      pointMass C (k-a)≤2*pointMass C k := by
  have hpr:∀p∈C,p.Prime:=fun p hp=>(hC p hp).1
  have h:=ess_universal_elemShift hT (fun p hp=>(hC p hp).2) hh hklo hkhi a ha
  have hZ:0<primeEulerProduct C:=by
    unfold primeEulerProduct
    exact Finset.prod_pos (fun _ _=>by positivity)
  unfold pointMass
  rw [←ess_weighted_count hpr k,←ess_weighted_count hpr (k-a)] at h
  refine ⟨le_of_mul_le_mul_left h.1 hZ,?_⟩
  apply le_of_mul_le_mul_left _ hZ
  calc
    _≤2*(primeEulerProduct C*eventProb C reciprocalBernoulli (fun S=>S.card=k)):=h.2
    _=_:=by ring

/-- Exact prefix integration with an arbitrary event depending only on the
previous finite prime prefix. No asymptotic approximation is used. -/
theorem ess_universal_prefix_split {P Q:Finset ℕ} (hQ:Q⊆P) {k:ℕ}
    (hk:Q.card≤k) (E:Finset ℕ→Prop) :
    eventProb P reciprocalBernoulli (fun S=>S.card=k ∧ E (S∩Q)) =
      sampleAvg Q reciprocalBernoulli
        (fun S=>eventIndicator (E S)*pointMass (P\Q) (k-S.card)) := by
  let C:=P\Q
  have hd:Disjoint Q C:=by
    rw [Finset.disjoint_left]
    intro p hpQ hpC
    exact (Finset.mem_sdiff.mp hpC).2 hpQ
  have he:Q∪C=P:=union_sdiff_of_subset hQ
  change sampleAvg P reciprocalBernoulli
    (fun S=>eventIndicator (S.card=k ∧ E (S∩Q))) =
      sampleAvg Q reciprocalBernoulli
        (fun S=>eventIndicator (E S)*pointMass C (k-S.card))
  conv_lhs => rw [←he,sampleAvg_disjoint_product Q C reciprocalBernoulli hd]
  apply sampleAvg_congr
  intro B hB
  have hkB:B.card≤k:=(Finset.card_le_card hB).trans hk
  calc
    _=sampleAvg C reciprocalBernoulli (fun R=>eventIndicator (E B)*
        eventIndicator (R.card=k-B.card)):=by
      apply sampleAvg_congr
      intro R hR
      have hdBR:Disjoint B R:=hd.mono hB hR
      rw [split_inter_left hd hB hR,Finset.card_union_of_disjoint hdBR]
      have hidx:B.card+R.card=k ↔ R.card=k-B.card:=by omega
      rw [hidx]
      by_cases hb:E B <;> by_cases hr:R.card=k-B.card <;> simp [hb,hr]
    _=_:=by rw [sampleAvg_smul] <;> rfl

/-- Exact conditional probability bound for the entire old prefix, written
without division so this also applies when the count event has zero mass. -/
theorem ess_universal_prefix_domination {T k:ℕ} {P Q:Finset ℕ}
    (hT:100≤T) (hP:∀p∈P,p.Prime∧T<p) (hQ:Q⊆P)
    (hh:1024≤harmMass (P\Q))
    (hklo:harmMass (P\Q)+(Q.card:ℝ)≤(k:ℝ))
    (hkhi:(k:ℝ)≤(1+1/(2*((Q.card:ℝ)+1)))*(harmMass (P\Q)-3/(T:ℝ)))
    (E:Finset ℕ→Prop) :
    eventProb P reciprocalBernoulli (fun S=>S.card=k ∧ E (S∩Q)) ≤
      2*eventProb Q reciprocalBernoulli E*
        eventProb P reciprocalBernoulli (fun S=>S.card=k) := by
  let C:=P\Q
  have hC:∀p∈C,p.Prime∧T<p:=fun p hp=>hP p (Finset.mem_sdiff.mp hp).1
  have hk:Q.card≤k:=by
    exact_mod_cast (show (Q.card:ℝ)≤(k:ℝ) by linarith)
  have hshift : ∀S⊆Q, pointMass C k≤pointMass C (k-S.card) ∧
      pointMass C (k-S.card)≤2*pointMass C k:=by
    intro S hS
    exact ess_universal_probShift hT hC hh hklo hkhi (Finset.card_le_card hS)
  have ha:∀p∈Q,0≤reciprocalBernoulli p∧reciprocalBernoulli p≤1:=
    fun p _=>reciprocalBernoulli_bounds p
  have hlow:pointMass C k≤eventProb P reciprocalBernoulli (fun S=>S.card=k):=by
    have he:=ess_universal_prefix_split hQ hk (fun _=>True)
    simp only [and_true,eventIndicator_pos trivial,one_mul] at he
    rw [he]
    rw [←sampleAvg_const Q reciprocalBernoulli (pointMass C k)]
    exact sampleAvg_mono ha (fun S hS=>(hshift S hS).1)
  have hnonneg:0≤eventProb Q reciprocalBernoulli E:=eventProb_nonneg ha E
  rw [ess_universal_prefix_split hQ hk E]
  calc
    _≤sampleAvg Q reciprocalBernoulli
        (fun S=>(2*pointMass C k)*eventIndicator (E S)):=by
      apply sampleAvg_mono ha
      intro S hS
      rw [mul_comm (2*pointMass C k)]
      apply mul_le_mul_of_nonneg_left (hshift S hS).2
      by_cases h:E S <;> simp [h]
    _=(2*pointMass C k)*eventProb Q reciprocalBernoulli E:=by
      rw [sampleAvg_smul] <;> rfl
    _=2*eventProb Q reciprocalBernoulli E*pointMass C k:=by ring
    _≤_:=mul_le_mul_of_nonneg_left hlow (by positivity)

#print axioms ess_universal_prefix_split
#print axioms ess_universal_prefix_domination

end
end ESS1967
