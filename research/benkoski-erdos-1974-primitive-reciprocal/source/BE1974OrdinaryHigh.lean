module
public import BE1974OrdinarySlots
public import BE1974OrdinaryFactorial
public import BE1974OrdinaryDrawsInclude

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped Classical BigOperators

noncomputable def highWitnessSets (T t : ℕ) : Finset (Finset ℕ) :=
  ((earlyPool T t ∪ latePool t).powerset).filter (fun S =>
    PrimitiveBad (∏ p∈S,p) ∧ (S∩latePool t = ∅ ∨ 888*t ≤ S.card))

lemma mem_highWitnessSets {T t : ℕ} {S : Finset ℕ} :
    S ∈ highWitnessSets T t ↔
      S ⊆ earlyPool T t ∪ latePool t ∧ PrimitiveBad (∏ p∈S,p) ∧
        (S∩latePool t = ∅ ∨ 888*t ≤ S.card) := by
  simp [highWitnessSets]

lemma subset_pool_split {P Q S : Finset ℕ} (hS : S ⊆ P ∪ Q) :
    (S∩P) ∪ (S∩Q) = S := by
  ext p
  constructor
  · intro hp
    rcases mem_union.mp hp with hp|hp <;> exact (mem_inter.mp hp).1
  · intro hp
    rcases mem_union.mp (hS hp) with h|h
    · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hp,h⟩))
    · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hp,h⟩))

lemma inter_pool_disjoint {P Q S : Finset ℕ} (hD : Disjoint P Q) :
    Disjoint (S∩P) (S∩Q) := by
  apply Finset.disjoint_left.mpr
  intro p h1 h2
  exact Finset.disjoint_left.mp hD (mem_inter.mp h1).2 (mem_inter.mp h2).2

lemma inter_pool_prod_inv {P Q S : Finset ℕ} (hS : S ⊆ P∪Q)
    (hD : Disjoint P Q) :
    (∏ p∈S∩P,(p:ℝ)⁻¹)*(∏ p∈S∩Q,(p:ℝ)⁻¹) =
      ((∏ p∈S,p : ℕ):ℝ)⁻¹ := by
  rw [←Finset.prod_union (inter_pool_disjoint (S:=S) hD),subset_pool_split hS,
    Finset.prod_inv_distrib,Nat.cast_prod]

lemma high_witness_probability {T t : ℕ} (ht : 0 < t)
    (hL : (622:ℝ)*(t:ℝ) ≤ harmMass (earlyPool T t))
    (hR : (69:ℝ)*(t:ℝ) ≤ harmMass (latePool t))
    (hU : harmMass (earlyPool T t) + harmMass (latePool t) ≤ (695:ℝ)*(t:ℝ))
    {S : Finset ℕ} (hS : S ∈ highWitnessSets T t) :
    pairProb (earlyPool T t) (latePool t) (622*t) (383*t)
      (fun f g => S ⊆ pickedSet f g) ≤ ((∏ p∈S,p:ℕ):ℝ)⁻¹ := by
  classical
  let P := earlyPool T t
  let Q := latePool t
  let S1 := S∩P
  let S2 := S∩Q
  let h1 := harmMass P
  let h2 := harmMass Q
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hh1 : 0 < h1 := (by positivity : 0 < (622:ℝ)*(t:ℝ)).trans_le hL
  have hh2 : 0 < h2 := (by positivity : 0 < (69:ℝ)*(t:ℝ)).trans_le hR
  have hs := (mem_highWitnessSets.mp hS)
  have hD : Disjoint P Q := ordinaryPools_disjoint T t
  have hS1 : S1 ⊆ P := fun p hp => (mem_inter.mp hp).2
  have hS2 : S2 ⊆ Q := fun p hp => (mem_inter.mp hp).2
  have hcard : S1.card+S2.card=S.card := by
    rw [←Finset.card_union_of_disjoint (inter_pool_disjoint (S:=S) hD),
      subset_pool_split hs.1]
  have hm :
      pairProb P Q (622*t) (383*t) (fun f g => S ⊆ pickedSet f g) ≤
      pairProb P Q (622*t) (383*t)
        (fun f g => S1 ⊆ univ.image f ∧ S2 ⊆ univ.image g) := by
    apply pairProb_mono hh1 hh2
    intro f hf g hg h
    have hp := mem_drawSupport.mp hf
    have hq := mem_drawSupport.mp hg
    constructor
    · intro p hpr
      exact pickedSet_left hp hq hD (h (mem_inter.mp hpr).1)
        (mem_inter.mp hpr).2
    · intro p hpr
      exact pickedSet_right hp hq hD (h (mem_inter.mp hpr).1)
        (mem_inter.mp hpr).2
  have hinc := pairProb_include_le P Q (622*t) (383*t) hh1 hh2 S1 S2 hS1 hS2
  have hmult :
      ((622*t).descFactorial S1.card:ℝ)/h1^S1.card *
      ((383*t).descFactorial S2.card:ℝ)/h2^S2.card ≤ 1 := by
    rcases hs.2.2 with he|he
    · have hs2 : S2 = ∅ := he
      rw [hs2]
      simp only [Finset.card_empty,Nat.descFactorial_zero,Nat.cast_one,pow_zero,
        div_one,mul_one]
      exact ordinary_descFactorial_ratio_le_one hh1 (by push_cast; exact hL)
    · by_cases hjl : S1.card≤622*t
      · by_cases hjr : S2.card≤383*t
        · exact ordinary_inclusion_multiplier_le_one ht hL hR hU hjl hjr
            (by rw [hcard]; exact he)
        · rw [Nat.descFactorial_of_lt (by omega : 383*t<S2.card)]
          simp
      · rw [Nat.descFactorial_of_lt (by omega : 622*t<S1.card)]
        simp
  apply hm.trans
  apply hinc.trans
  have hprod := inter_pool_prod_inv hs.1 hD
  change (∏p∈S1,(p:ℝ)⁻¹)*(∏p∈S2,(p:ℝ)⁻¹)=_ at hprod
  calc
    _ = ((∏p∈S1,(p:ℝ)⁻¹)*(∏p∈S2,(p:ℝ)⁻¹)) *
        (((622*t).descFactorial S1.card:ℝ)/h1^S1.card *
          ((383*t).descFactorial S2.card:ℝ)/h2^S2.card) := by ring
    _ ≤ ((∏p∈S1,(p:ℝ)⁻¹)*(∏p∈S2,(p:ℝ)⁻¹))*1 :=
      mul_le_mul_of_nonneg_left hmult (by positivity)
    _ = _ := by rw [mul_one,hprod]

lemma high_witness_union_probability {T t : ℕ} (ht : 0 < t)
    (hL : (622:ℝ)*(t:ℝ) ≤ harmMass (earlyPool T t))
    (hR : (69:ℝ)*(t:ℝ) ≤ harmMass (latePool t))
    (hU : harmMass (earlyPool T t) + harmMass (latePool t) ≤ (695:ℝ)*(t:ℝ)) :
    pairProb (earlyPool T t) (latePool t) (622*t) (383*t)
      (fun f g => ∃ S∈highWitnessSets T t,S⊆pickedSet f g) ≤
      ∑ S∈highWitnessSets T t,((∏ p∈S,p:ℕ):ℝ)⁻¹ := by
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hh1 := (by positivity : (0:ℝ)<622*(t:ℝ)).trans_le hL
  have hh2 := (by positivity : (0:ℝ)<69*(t:ℝ)).trans_le hR
  apply (pairProb_union_le _ _ _ _ hh1 hh2 _ _).trans
  exact Finset.sum_le_sum (fun S hS=>high_witness_probability ht hL hR hU hS)

end BenkoskiErdos1974
