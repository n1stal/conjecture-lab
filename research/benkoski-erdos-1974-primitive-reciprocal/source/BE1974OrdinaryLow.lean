module
public import BE1974OrdinarySlots
public import BE1974OrdinaryRoots
public import BE1974OrdinaryDrawsFiber

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped Classical BigOperators

abbrev LowIndex (t : ℕ) := Finset (Fin (622*t) ⊕ Fin (383*t)) × Fin (383*t)

noncomputable def lowIndices (t : ℕ) : Finset (LowIndex t) :=
  (univ : Finset (Fin (622*t) ⊕ Fin (383*t))).powerset ×ˢ univ

lemma lowIndices_card (t : ℕ) : (lowIndices t).card = 2^(1005*t)*(383*t) := by
  simp only [lowIndices,Finset.card_product,Finset.card_powerset,Finset.card_univ,
    Fintype.card_sum,Fintype.card_fin]
  rw [show 622*t+383*t=1005*t by omega]

/-- The small primitive witness at a particular late slot, restricted to
the no-repeat event. -/
def LowWitnessEvent (t : ℕ) (v : LowIndex t) (f : Fin (622*t) → ℕ)
    (g : Fin (383*t) → ℕ) : Prop :=
  Function.Injective f ∧ Function.Injective g ∧
    Sum.inr v.2 ∈ v.1 ∧ v.1.card < 888*t ∧
      PrimitiveBad (∏ j∈v.1,slotVal f g j)

lemma low_witness_fiber_cap {T t : ℕ} (v : LowIndex t)
    {f : Fin (622*t) → ℕ} {g : Fin (383*t) → ℕ}
    (hf : f ∈ drawSupport (earlyPool T t) (622*t))
    (hg : g ∈ drawSupport (latePool t) (383*t)) :
    ((latePool t).filter (fun p =>
        LowWitnessEvent t v f (Function.update g v.2 p))).card ≤ ordinaryRootCap t := by
  classical
  let P := earlyPool T t
  let Q := latePool t
  let I := v.1
  let i := v.2
  let m : ℕ := ∏ j∈I.erase (Sum.inr i),slotVal f g j
  let R : Finset ℕ := if Squarefree m ∧ m.primeFactors.card ≤ 888*t then
      primitivePrimeExtensions Q m else ∅
  have hR : R.card ≤ ordinaryRootCap t := by
    unfold R
    split
    · rename_i h
      exact primitivePrimeExtensions_small_card Q h.1 h.2
    · simp
  apply (Finset.card_le_card (t:=R) ?_).trans hR
  intro p hp
  have hpQ : p∈Q := (mem_filter.mp hp).1
  obtain ⟨hfinj,hginj,hi,hJ,hbad⟩ := (mem_filter.mp hp).2
  let g' := Function.update g i p
  have hfP : ∀j,f j∈P := mem_drawSupport.mp hf
  have hgQ : ∀j,g j∈Q := mem_drawSupport.mp hg
  have hg'Q : ∀j,g' j∈Q := by
    intro j
    by_cases hj:j=i
    · subst j
      simpa [g'] using hpQ
    · simpa [g',Function.update_of_ne hj] using hgQ j
  have hD : Disjoint P Q := ordinaryPools_disjoint T t
  have hslot : Function.Injective (slotVal f g') :=
    slotVal_injective hfP hg'Q hD hfinj hginj
  have hprime : ∀j,Nat.Prime (slotVal f g' j) := by
    intro j
    rcases mem_union.mp (slotVal_mem_union hfP hg'Q j) with hj|hj
    · exact earlyPool_prime hj
    · exact latePool_prime hj
  let J := I.erase (Sum.inr i)
  have hmEq : (∏j∈J,slotVal f g' j)=m :=
    erasing_late_slot_invariant f g I i p
  have hms := slotSubset_squarefree J hprime hslot
  rw [hmEq] at hms
  change I.card < 888*t at hJ
  have hmc : m.primeFactors.card ≤ 888*t := by
    rw [hms.2]
    exact (Finset.card_erase_le).trans (by omega : I.card ≤ 888*t)
  have hn : ¬ slotVal f g' (Sum.inr i) ∣ ∏j∈J,slotVal f g' j :=
    slotSubset_erase_not_dvd I (Sum.inr i) hprime hslot
  rw [hmEq] at hn
  have hpval : slotVal f g' (Sum.inr i)=p := by simp [slotVal,g']
  rw [hpval] at hn
  have hprod : m*p=∏j∈I,slotVal f g' j := by
    rw [←hmEq,←hpval]
    exact Finset.prod_erase_mul I (slotVal f g') hi
  have hprim : PrimitiveBad (m*p) := by
    rw [hprod]
    exact hbad
  have hcond : Squarefree m ∧ m.primeFactors.card≤888*t := ⟨hms.1,hmc⟩
  change p∈R
  rw [show R=primitivePrimeExtensions Q m by simp only [R,if_pos hcond]]
  exact mem_filter.mpr ⟨hpQ,latePool_prime hpQ,hn,hprim⟩

lemma low_witness_probability {T t : ℕ} (v : LowIndex t)
    (hL : 0 < harmMass (earlyPool T t)) (hR : 0 < harmMass (latePool t)) :
    pairProb (earlyPool T t) (latePool t) (622*t) (383*t) (LowWitnessEvent t v)
      ≤ (ordinaryRootCap t:ℝ)/(harmMass (latePool t)*(ordinaryLower t:ℝ)) := by
  apply pairProb_late_fiber_le hL hR v.2 (ordinaryLower t) (ordinaryRootCap t)
    (fun p hp=>latePool_gt hp) (ordinaryLower_pos t)
  intro f hf g hg
  exact low_witness_fiber_cap v hf hg

lemma low_witness_union_probability {T t : ℕ} (ht : 3 ≤ t)
    (hL : 0 < harmMass (earlyPool T t))
    (hR : (69:ℝ)*(t:ℝ) ≤ harmMass (latePool t)) :
    pairProb (earlyPool T t) (latePool t) (622*t) (383*t)
      (fun f g=>∃ v∈lowIndices t,LowWitnessEvent t v f g) ≤ 1/100 := by
  have htR : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have hpR : 0<harmMass (latePool t) :=
    (by positivity : 0<(69:ℝ)*(t:ℝ)).trans_le hR
  let z : ℝ := ordinaryLower t
  let h2 := harmMass (latePool t)
  let C : ℝ := ordinaryRootCap t
  have hz : 0<z := by
    change (0:ℝ)<(ordinaryLower t:ℝ)
    exact_mod_cast ordinaryLower_pos t
  have hC : 0≤C := by positivity
  have hratio : ((383*t:ℕ):ℝ)/h2 ≤ 6 := by
    apply (div_le_iff₀ hpR).2
    push_cast
    nlinarith
  have hu := pairProb_union_le (earlyPool T t) (latePool t) (622*t) (383*t)
    hL hpR (lowIndices t) (LowWitnessEvent t)
  apply hu.trans
  calc
    _ ≤ ∑ _v∈lowIndices t,C/(h2*z) := Finset.sum_le_sum
      (fun v hv=>low_witness_probability v hL hpR)
    _ = ((lowIndices t).card:ℝ)*(C/(h2*z)) := by simp
    _ = C*(2:ℝ)^(1005*t)*(((383*t:ℕ):ℝ)/h2)/z := by
      rw [lowIndices_card]
      push_cast
      field_simp [show h2 ≠ 0 from hpR.ne',hz.ne']
      <;> ring
    _ ≤ C*(2:ℝ)^(1005*t)*6/z := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio (by positivity)) hz.le
    _ ≤ 1/100 := ordinary_small_root_ratio ht

end BenkoskiErdos1974
