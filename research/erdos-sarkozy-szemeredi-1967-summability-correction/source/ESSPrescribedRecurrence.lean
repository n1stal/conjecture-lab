module
public import ESSWeightedCount

@[expose] public section
namespace ESS1967
open Finset BenkoskiErdos1974
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 600000

/-- Reciprocal weight on actual selected subsets. -/
def presWeight (S:Finset ℕ) : ℝ := ∏p∈S,(p:ℝ)⁻¹

def weightedMoment (P:Finset ℕ)(k:ℕ)(f:Finset ℕ→ℝ) : ℝ :=
  ∑ S∈P.powersetCard k,presWeight S*f S

theorem presWeight_nonneg (S:Finset ℕ) : 0≤presWeight S :=
  Finset.prod_nonneg (fun _ _=>by positivity)

theorem weightedMoment_one (P:Finset ℕ)(k:ℕ) :
    weightedMoment P k (fun _=>1)=elemWeight P k := by
  simp [weightedMoment,presWeight,elemWeight]

/-- Exact interchange of summation over selected elements and subsets. -/
theorem weightedMoment_mark (P B:Finset ℕ)(k:ℕ)(c:ℕ→ℝ) :
    weightedMoment P k (fun S=>∑p∈S∩B,c p)=
      ∑p∈B,c p*∑S∈(P.powersetCard k).filter (fun S=>p∈S),presWeight S := by
  classical
  unfold weightedMoment
  calc
    _=∑S∈P.powersetCard k,∑p∈B,if p∈S then c p*presWeight S else 0:=by
      apply Finset.sum_congr rfl
      intro S _
      have he : B.filter (fun p=>p∈S)=S∩B := by
        ext p
        simp [and_comm]
      change presWeight S*(∑p∈S∩B,c p)=_
      rw [←he,Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hpS:p∈S <;> simp [hpS,mul_comm]
    _=_:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum,Finset.sum_filter]

theorem elemWeight_include_cap_real {T k:ℕ}{P:Finset ℕ}{p:ℕ}
    (hT:100≤T)(hh:1024≤harmMass P)(hk:(k:ℝ)≤2*harmMass P)
    (hP:∀x∈P,T<x)(hp:p∈P) :
    (∑S∈(P.powersetCard k).filter (fun S=>p∈S),presWeight S)
      ≤ (3/(p:ℝ))*elemWeight P k := by
  classical
  cases k with
  | zero =>
    simp only [Finset.powersetCard_zero]
    have he : ({∅}:Finset (Finset ℕ)).filter (fun S=>p∈S)=∅ := by simp
    rw [he,Finset.sum_empty]
    exact mul_nonneg (by positivity) (elemWeight_nonneg P 0)
  | succ r =>
    have htr:(100:ℝ)≤T:=by exact_mod_cast hT
    have hr:(r:ℝ)+1≤2*harmMass P:=by simpa using hk
    have hdiv : (r:ℝ)/(T:ℝ)≤(r:ℝ)/100 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) htr
    have hs:((r:ℝ)+1)/3≤harmMass P-(r:ℝ)/(T:ℝ):=by linarith
    have h0:=elemWeight_succ_lower (show 0<T by omega) hP r
    have hc:((r:ℝ)+1)/3*elemWeight P r≤((r+1:ℕ):ℝ)*elemWeight P (r+1):=
      (mul_le_mul_of_nonneg_right hs (elemWeight_nonneg P r)).trans h0
    have h1:elemWeight P r≤3*elemWeight P (r+1):=by
      apply le_of_mul_le_mul_left _ (show 0<(r:ℝ)+1 by positivity)
      push_cast at hc
      linarith
    change (∑S∈(P.powersetCard (r+1)).filter (fun S=>p∈S),∏x∈S,(x:ℝ)⁻¹)≤_
    rw [elemWeight_include hp]
    calc
      _≤(p:ℝ)⁻¹*elemWeight P r:=
        mul_le_mul_of_nonneg_left (elemWeight_mono (Finset.erase_subset _ _) r) (by positivity)
      _≤(p:ℝ)⁻¹*(3*elemWeight P (r+1)):=mul_le_mul_of_nonneg_left h1 (by positivity)
      _=_:=by ring

theorem elemWeight_erase_lower {T k:ℕ}{P:Finset ℕ}{p:ℕ}
    (hT:100≤T)(hh:1024≤harmMass P)(hk:(k:ℝ)≤2*harmMass P)
    (hP:∀x∈P,T<x)(hp:p∈P) :
    (1-3/(p:ℝ))*elemWeight P k≤elemWeight (P.erase p) k := by
  classical
  have he:(P.powersetCard k).filter (fun S=>p∉S)=(P.erase p).powersetCard k:=by
    ext S
    simp only [Finset.mem_filter,Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hs,hc⟩,hn⟩
      exact ⟨fun x hx=>Finset.mem_erase.mpr ⟨fun h=>hn (h ▸ hx),hs hx⟩,hc⟩
    · rintro ⟨hs,hc⟩
      exact ⟨⟨hs.trans (Finset.erase_subset _ _),hc⟩,
        fun h=>Finset.notMem_erase _ _ (hs h)⟩
  have hsplit:=Finset.sum_filter_add_sum_filter_not (P.powersetCard k)
    (fun S:Finset ℕ=>p∈S) presWeight
  rw [he] at hsplit
  change (∑S∈(P.powersetCard k).filter (fun S=>p∈S),presWeight S)+
    elemWeight (P.erase p) k=elemWeight P k at hsplit
  have h:=elemWeight_include_cap_real hT hh hk hP hp
  linarith

/-- Refined recurrence: expected discarded harmonic mass at fixed count is
at most three times the full reciprocal-square tail. -/
theorem elemWeight_succ_refined {T k:ℕ}{P:Finset ℕ}
    (hT:100≤T)(hh:1024≤harmMass P)(hk:(k:ℝ)≤2*harmMass P)
    (hP:∀x∈P,T<x) :
    (harmMass P-3/(T:ℝ))*elemWeight P k≤((k+1:ℕ):ℝ)*elemWeight P (k+1) := by
  have hs : weightedMoment P k harmMass≤3/(T:ℝ)*elemWeight P k:=by
    calc
      _=weightedMoment P k (fun S=>∑p∈S∩P,(p:ℝ)⁻¹):=by
        unfold weightedMoment
        apply Finset.sum_congr rfl
        intro S hS
        change presWeight S*harmMass S=presWeight S*(∑p∈S∩P,(p:ℝ)⁻¹)
        rw [Finset.inter_eq_left.mpr (Finset.mem_powersetCard.mp hS).1] <;> rfl
      _=∑p∈P,(p:ℝ)⁻¹*∑S∈(P.powersetCard k).filter (fun S=>p∈S),presWeight S:=
        weightedMoment_mark _ _ _ _
      _≤∑p∈P,(p:ℝ)⁻¹*(3/(p:ℝ)*elemWeight P k):=by
        apply Finset.sum_le_sum
        intro p hp
        exact mul_le_mul_of_nonneg_left (elemWeight_include_cap_real hT hh hk hP hp) (by positivity)
      _=(∑p∈P,((p:ℝ)^2)⁻¹)*(3*elemWeight P k):=by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p _
        simp only [inv_pow,div_eq_mul_inv]
        ring
      _≤(T:ℝ)⁻¹*(3*elemWeight P k):=
        mul_le_mul_of_nonneg_right (square_inverse_sum_tail T (by omega) P hP)
          (mul_nonneg (by norm_num) (elemWeight_nonneg P k))
      _=_:=by ring
  have he:((k+1:ℕ):ℝ)*elemWeight P (k+1)=
      harmMass P*elemWeight P k-weightedMoment P k harmMass:=by
    rw [elemWeight_recurrence,weightedMoment,elemWeight]
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S hS
    have hd:harmMass (P\S)+harmMass S=harmMass P:=by
      unfold harmMass
      exact Finset.sum_sdiff (Finset.mem_powersetCard.mp hS).1
    unfold presWeight
    rw [show harmMass (P\S)=harmMass P-harmMass S by linarith]
    ring
  rw [he]
  linarith

theorem ess_card_include_real {T k p:ℕ}{P:Finset ℕ}
    (hT:100≤T)(hh:1024≤harmMass P)(hk:(k:ℝ)≤2*harmMass P)
    (hP:∀x∈P,x.Prime∧T<x)(hp:p∈P) :
    eventProb P reciprocalBernoulli (fun S=>S.card=k∧p∈S)≤
      (3/(p:ℝ))*eventProb P reciprocalBernoulli (fun S=>S.card=k) := by
  have hpP:∀x∈P,x.Prime:=fun x hx=>(hP x hx).1
  have hZ:0<primeEulerProduct P:=by
    unfold primeEulerProduct
    exact Finset.prod_pos (fun _ _=>by positivity)
  have h:=elemWeight_include_cap_real hT hh hk (fun x hx=>(hP x hx).2) hp
  change (∑S∈(P.powersetCard k).filter (fun S=>p∈S),∏x∈S,(x:ℝ)⁻¹)≤_ at h
  rw [←ess_weighted_count_include hpP,←ess_weighted_count hpP] at h
  apply le_of_mul_le_mul_left _ hZ
  calc
    _≤(3/(p:ℝ))*(primeEulerProduct P*eventProb P reciprocalBernoulli (fun S=>S.card=k)):=h
    _=_:=by ring

#print axioms elemWeight_succ_refined
#print axioms ess_card_include_real

end
end ESS1967
