module
public import ESSWeightedCountTail

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
set_option maxHeartbeats 600000

theorem ess_weighted_event {P:Finset ℕ} (hP:∀p∈P,p.Prime) (E:Finset ℕ→Prop) :
    primeEulerProduct P * eventProb P reciprocalBernoulli E =
      ∑ S∈P.powerset.filter E, ∏p∈S,(p:ℝ)⁻¹ := by
  classical
  unfold eventProb sampleAvg
  rw [Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S hS
  rw [←mul_assoc,primeEulerProduct_mul_sampleWeight (Finset.mem_powerset.mp hS) hP,
    chosenPrimeProduct,Nat.cast_prod,Finset.prod_inv_distrib]
  by_cases he:E S
  · simp only [eventIndicator_pos he,ite_eq_left he,mul_one]
  · simp only [eventIndicator_neg he,ite_eq_right he,mul_zero]

theorem ess_weighted_count {P:Finset ℕ} (hP:∀p∈P,p.Prime) (r:ℕ) :
    primeEulerProduct P * eventProb P reciprocalBernoulli (fun S=>S.card=r)=elemWeight P r := by
  rw [ess_weighted_event hP]
  unfold elemWeight
  congr 1
  ext S
  simp [Finset.mem_powersetCard]

theorem ess_weighted_count_include {P:Finset ℕ} (hP:∀p∈P,p.Prime) (r p:ℕ) :
    primeEulerProduct P * eventProb P reciprocalBernoulli (fun S=>S.card=r∧p∈S)=
      ∑S∈(P.powersetCard r).filter (fun S=>p∈S),∏a∈S,(a:ℝ)⁻¹ := by
  rw [ess_weighted_event hP]
  congr 1
  ext S
  simp [Finset.mem_powersetCard,and_assoc]

theorem ess_weighted_count_interval {P:Finset ℕ} (hP:∀p∈P,p.Prime) (r L:ℕ) :
    primeEulerProduct P*eventProb P reciprocalBernoulli
      (fun S=>r≤S.card∧S.card≤L)=∑i∈Icc r L,elemWeight P i := by
  rw [ess_weighted_event hP]
  unfold elemWeight
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun S _=>⟨S.card,S⟩) (fun a _=>a.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have h : S∈P.powerset ∧ (r≤S.card∧S.card≤L) := by
      simpa only [Finset.mem_filter] using hS
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr h.2,
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp h.1,rfl⟩⟩
  · intro a ha
    have h:=Finset.mem_sigma.mp ha
    have hS:=Finset.mem_powersetCard.mp h.2
    have hi:=Finset.mem_Icc.mp h.1
    simp only [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr hS.1,by rw [hS.2];exact hi⟩
  · intros
    rfl
  · intro a ha
    have h := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp ha).2
    rcases a with ⟨i,S⟩
    change (⟨S.card,S⟩:Sigma (fun _ : ℕ=>Finset ℕ))=⟨i,S⟩
    rw [h.2]
  · intros
    rfl

theorem ess_tail_le_point {T q r : ℕ} {P:Finset ℕ}
    (_hT:100≤T) (hq:0<q) (hr:q^2+1≤r)
    (hH:harmMass P≤(q:ℝ)^2+1) (hP:∀p∈P,p.Prime∧T<p) :
    eventProb P reciprocalBernoulli (fun S=>r≤S.card∧S.card≤2*q^2) ≤
      (3*((q:ℝ)+1))*eventProb P reciprocalBernoulli (fun S=>S.card=r) := by
  have hp:∀p∈P,p.Prime := fun p hp=>(hP p hp).1
  have hZ : 0<primeEulerProduct P := by
    unfold primeEulerProduct
    exact Finset.prod_pos (fun p _=>by positivity)
  have hm := elemWeight_tail hq hH hr (2*q^2)
  have h₂ : (2*(q:ℝ)+1)*elemWeight P r ≤ 3*((q:ℝ)+1)*elemWeight P r := by
    apply mul_le_mul_of_nonneg_right _ (elemWeight_nonneg P r)
    linarith [show 0≤(q:ℝ) by positivity]
  have h := hm.trans h₂
  rw [←ess_weighted_count_interval hp,←ess_weighted_count hp] at h
  apply le_of_mul_le_mul_left _ hZ
  calc
    _ ≤ 3*((q:ℝ)+1)*(primeEulerProduct P *
        eventProb P reciprocalBernoulli (fun S=>S.card=r)) := h
    _ = _ := by ring

theorem ess_card_include_le {T d ell p:ℕ} {P:Finset ℕ}
    (hT:100≤T) (hd:1≤d) (hEll:ell≤2*d)
    (hMass:(d:ℝ)-1/(T:ℝ)≤harmMass P)
    (_hMassU:harmMass P≤(d:ℝ)+1/(T:ℝ))
    (hP:∀x∈P,x.Prime∧T<x) (hp:p∈P) :
    eventProb P reciprocalBernoulli (fun S=>S.card=ell∧p∈S) ≤
      (3/(p:ℝ))*eventProb P reciprocalBernoulli (fun S=>S.card=ell) := by
  have hPrime:∀p∈P,p.Prime := fun p hp=>(hP p hp).1
  have hZ : 0<primeEulerProduct P := by
    unfold primeEulerProduct
    exact Finset.prod_pos (fun p _=>by positivity)
  have h := elemWeight_include_cap hT hd hEll hMass (fun x hx=>(hP x hx).2) hp
  rw [←ess_weighted_count_include hPrime,←ess_weighted_count hPrime] at h
  apply le_of_mul_le_mul_left _ hZ
  calc
    _ ≤ (3/(p:ℝ))*(primeEulerProduct P *
        eventProb P reciprocalBernoulli (fun S=>S.card=ell)) := h
    _ = _ := by ring

#print axioms ess_tail_le_point
#print axioms ess_card_include_le

end ESS1967
