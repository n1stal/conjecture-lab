module
public import ESSWeightedCount
public import ESSBernoulliSplit

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
set_option maxHeartbeats 600000

private theorem ess_eventProb_congr {P:Finset ℕ} {E F:Finset ℕ→Prop}
    (h:∀S⊆P,E S↔F S) :
    eventProb P reciprocalBernoulli E=eventProb P reciprocalBernoulli F := by
  unfold eventProb
  apply sampleAvg_congr
  intro S hS
  rw [propext (h S hS)]

private theorem ess_eventProb_zero {P:Finset ℕ} {E:Finset ℕ→Prop}
    (h:∀S⊆P,¬E S) :
    eventProb P reciprocalBernoulli E=0 := by
  unfold eventProb
  calc
    _=sampleAvg P reciprocalBernoulli (fun _=>0) := by
      apply sampleAvg_congr
      intro S hS
      exact eventIndicator_neg (h S hS)
    _=0 := sampleAvg_const _ _ _

/-- Inclusion bound after any conditioning event fixed by the count vector
and fixing a single selected prime in one capped band. -/
theorem ess_conditional_band_include {T d n p:ℕ} {P B:Finset ℕ}
    (hB:B⊆P) (hT:100≤T) (hd:1≤d)
    (hMass:(d:ℝ)-1/(T:ℝ)≤harmMass B)
    (hMassU:harmMass B≤(d:ℝ)+1/(T:ℝ))
    (hPrime:∀x∈B,x.Prime∧T<x) (hp:p∈B)
    (E:Finset ℕ→Prop)
    (hcard:∀U⊆P,E U→U.card=n)
    (hcap:∀U⊆P,E U→(U∩B).card≤2*d)
    (hcongr:∀S⊆P\B,∀R R':Finset ℕ,R⊆B→R'⊆B→R.card=R'.card→
      (E (S∪R) ↔ E (S∪R'))) :
    eventProb P reciprocalBernoulli (fun U=>E U∧p∈U) ≤
      (3/(p:ℝ))*eventProb P reciprocalBernoulli E := by
  let A:=P\B
  have hAB : A∪B=P := by
    dsimp [A]
    rw [union_comm,Finset.union_sdiff_of_subset hB]
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    exact (Finset.mem_sdiff.mp hx).2 hxB
  have hA:A⊆P := Finset.sdiff_subset
  have hsplit1 :
      eventProb P reciprocalBernoulli (fun U=>E U∧p∈U) =
        sampleAvg A reciprocalBernoulli
          (fun S=>eventProb B reciprocalBernoulli (fun R=>E (S∪R)∧p∈R)) := by
    unfold eventProb
    rw [←hAB,sampleAvg_disjoint_product A B reciprocalBernoulli hdis]
    apply sampleAvg_congr
    intro S hS
    apply sampleAvg_congr
    intro R _
    have hn : p∉S := fun hs=>Finset.disjoint_left.mp hdis (hS hs) hp
    simp only [Finset.mem_union,hn,false_or]
  have hsplit2 :
      eventProb P reciprocalBernoulli E =
        sampleAvg A reciprocalBernoulli
          (fun S=>eventProb B reciprocalBernoulli (fun R=>E (S∪R))) := by
    unfold eventProb
    rw [←hAB,sampleAvg_disjoint_product A B reciprocalBernoulli hdis]
  rw [hsplit1,hsplit2,←sampleAvg_smul]
  apply sampleAvg_mono (fun x _=>reciprocalBernoulli_bounds x)
  intro S hS
  have hU (R:Finset ℕ) (hR:R⊆B) : S∪R⊆P :=
    Finset.union_subset (hS.trans hA) (hR.trans hB)
  by_cases hex : ∃R:Finset ℕ,R⊆B∧E (S∪R)
  · obtain ⟨R₀,hR₀,hE₀⟩:=hex
    have hRcap : R₀.card≤2*d := by
      have hi:=hcap _ (hU R₀ hR₀) hE₀
      rw [split_inter_right hdis hS hR₀] at hi
      exact hi
    have hiff (R:Finset ℕ) (hR:R⊆B) : E (S∪R)↔R.card=R₀.card := by
      constructor
      · intro he
        have h1:=hcard _ (hU R hR) he
        have h2:=hcard _ (hU R₀ hR₀) hE₀
        rw [Finset.card_union_of_disjoint (hdis.mono hS hR)] at h1
        rw [Finset.card_union_of_disjoint (hdis.mono hS hR₀)] at h2
        omega
      · intro he
        exact (hcongr S hS R R₀ hR hR₀ he).mpr hE₀
    have hinc (R:Finset ℕ) (hR:R⊆B) : (E (S∪R)∧p∈R)↔(R.card=R₀.card∧p∈R) :=
      and_congr (hiff R hR) Iff.rfl
    rw [ess_eventProb_congr hinc,ess_eventProb_congr hiff]
    exact ess_card_include_le hT hd hRcap hMass hMassU hPrime hp
  · have hne (R:Finset ℕ) (hR:R⊆B) : ¬E (S∪R) := fun he=>hex ⟨R,hR,he⟩
    rw [ess_eventProb_zero (fun R hR he=>hne R hR he.1),ess_eventProb_zero hne,mul_zero]

#print axioms ess_conditional_band_include

end ESS1967
