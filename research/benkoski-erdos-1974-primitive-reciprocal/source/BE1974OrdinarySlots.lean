module
public import BE1974OrdinaryBase
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace BenkoskiErdos1974
open Finset
open scoped Classical BigOperators

def slotVal {k l : ℕ} (f : Fin k → ℕ) (g : Fin l → ℕ) :
    Fin k ⊕ Fin l → ℕ := Sum.elim f g

noncomputable def pickedSet {k l : ℕ} (f : Fin k → ℕ) (g : Fin l → ℕ) :
    Finset ℕ := univ.image (slotVal f g)

lemma slotVal_inl {k l : ℕ} (f : Fin k → ℕ) (g : Fin l → ℕ) (i : Fin k) :
    slotVal f g (Sum.inl i) = f i := rfl

lemma slotVal_inr {k l : ℕ} (f : Fin k → ℕ) (g : Fin l → ℕ) (i : Fin l) :
    slotVal f g (Sum.inr i) = g i := rfl

lemma slotVal_injective {k l : ℕ} {P Q : Finset ℕ} {f : Fin k → ℕ}
    {g : Fin l → ℕ} (hP : ∀i,f i∈P) (hQ : ∀i,g i∈Q)
    (hD : Disjoint P Q) (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (slotVal f g) := by
  intro a b he
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (hf he)
    | inr j =>
      exfalso
      have he' : f i = g j := he
      exact Finset.disjoint_left.mp hD (hP i) (by simpa only [he'] using hQ j)
  | inr i =>
    cases b with
    | inl j =>
      exfalso
      have he' : g i = f j := he
      exact Finset.disjoint_left.mp hD (hP j) (by simpa only [he'] using hQ i)
    | inr j => exact congrArg Sum.inr (hg he)

lemma slotVal_mem_union {k l : ℕ} {P Q : Finset ℕ}
    {f : Fin k → ℕ} {g : Fin l → ℕ} (hP : ∀i,f i∈P) (hQ : ∀i,g i∈Q)
    (i : Fin k ⊕ Fin l) : slotVal f g i ∈ P ∪ Q := by
  cases i with
  | inl j => exact mem_union_left _ (hP j)
  | inr j => exact mem_union_right _ (hQ j)

lemma pickedSet_subset {k l : ℕ} {P Q : Finset ℕ}
    {f : Fin k → ℕ} {g : Fin l → ℕ} (hP : ∀i,f i∈P) (hQ : ∀i,g i∈Q) :
    pickedSet f g ⊆ P ∪ Q := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact slotVal_mem_union hP hQ i

lemma pickedSet_card {k l : ℕ} {f : Fin k → ℕ} {g : Fin l → ℕ}
    (hf : Function.Injective (slotVal f g)) : (pickedSet f g).card = k+l := by
  unfold pickedSet
  rw [Finset.card_image_of_injective _ hf]
  simp

lemma pickedSet_left {k l : ℕ} {P Q : Finset ℕ}
    {f : Fin k → ℕ} {g : Fin l → ℕ} (hP : ∀i,f i∈P) (hQ : ∀i,g i∈Q)
    (hD : Disjoint P Q) {p : ℕ} (hp : p ∈ pickedSet f g) (hs : p ∈ P) :
    p ∈ (univ.image f) := by
  obtain ⟨i,hi,he⟩ := mem_image.mp hp
  cases i with
  | inl j => exact mem_image.mpr ⟨j,mem_univ _,he⟩
  | inr j =>
    exfalso
    apply Finset.disjoint_left.mp hD hs
    change g j = p at he
    simpa only [he] using hQ j

lemma pickedSet_right {k l : ℕ} {P Q : Finset ℕ}
    {f : Fin k → ℕ} {g : Fin l → ℕ} (hP : ∀i,f i∈P) (hQ : ∀i,g i∈Q)
    (hD : Disjoint P Q) {p : ℕ} (hp : p ∈ pickedSet f g) (hs : p ∈ Q) :
    p ∈ (univ.image g) := by
  obtain ⟨i,hi,he⟩ := mem_image.mp hp
  cases i with
  | inl j =>
    exfalso
    apply Finset.disjoint_left.mp hD ?_ hs
    change f j = p at he
    simpa only [he] using hP j
  | inr j => exact mem_image.mpr ⟨j,mem_univ _,he⟩

/-- The exact chosen slots of a prime subset. -/
noncomputable def witnessSlots {k l : ℕ} (f : Fin k → ℕ) (g : Fin l → ℕ)
    (S : Finset ℕ) : Finset (Fin k ⊕ Fin l) :=
  univ.filter (fun i => slotVal f g i ∈ S)

lemma witnessSlots_image {k l : ℕ} {f : Fin k → ℕ} {g : Fin l → ℕ}
    {S : Finset ℕ} (h : S ⊆ pickedSet f g) :
    (witnessSlots f g S).image (slotVal f g) = S := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  · intro hp
    obtain ⟨i,hi,he⟩ := mem_image.mp (h hp)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa only [he] using hp⟩,he⟩

lemma witnessSlots_card {k l : ℕ} {f : Fin k → ℕ} {g : Fin l → ℕ}
    {S : Finset ℕ} (h : S ⊆ pickedSet f g)
    (hinj : Function.Injective (slotVal f g)) :
    (witnessSlots f g S).card = S.card := by
  calc
    _ = ((witnessSlots f g S).image (slotVal f g)).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ = S.card := congrArg Finset.card (witnessSlots_image h)

lemma witnessSlots_prod {k l : ℕ} {f : Fin k → ℕ} {g : Fin l → ℕ}
    {S : Finset ℕ} (h : S ⊆ pickedSet f g)
    (hinj : Function.Injective (slotVal f g)) :
    (∏ i ∈ witnessSlots f g S,slotVal f g i) = ∏p∈S,p := by
  calc
    _ = ∏p∈(witnessSlots f g S).image (slotVal f g),p :=
      (Finset.prod_image hinj.injOn).symm
    _ = _ := by rw [witnessSlots_image h]

lemma witnessSlots_late {k l : ℕ} {P Q : Finset ℕ}
    {f : Fin k → ℕ} {g : Fin l → ℕ} (hP : ∀i,f i∈P) (hQ : ∀i,g i∈Q)
    (hD : Disjoint P Q) {S : Finset ℕ} (h : S ⊆ pickedSet f g)
    (hS : (S∩Q).Nonempty) :
    ∃ i : Fin l, Sum.inr i ∈ witnessSlots f g S := by
  obtain ⟨p,hp⟩ := hS
  have hpS := (mem_inter.mp hp).1
  have hpQ := (mem_inter.mp hp).2
  obtain ⟨i,hi,he⟩ := mem_image.mp (pickedSet_right hP hQ hD (h hpS) hpQ)
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  change g i ∈ S
  simpa only [he] using hpS

lemma erasing_late_slot_invariant {k l : ℕ} (f : Fin k → ℕ)
    (g : Fin l → ℕ) (I : Finset (Fin k ⊕ Fin l)) (i : Fin l) (p : ℕ) :
    (∏ j ∈ I.erase (Sum.inr i),slotVal f (Function.update g i p) j) =
      ∏ j ∈ I.erase (Sum.inr i),slotVal f g j := by
  classical
  apply Finset.prod_congr rfl
  intro j hj
  have hne := (mem_erase.mp hj).1
  cases j with
  | inl a => rfl
  | inr a =>
    change Function.update g i p a = g a
    apply Function.update_of_ne
    intro he
    exact hne (congrArg Sum.inr he)

lemma slotSubset_squarefree {k l : ℕ} {f : Fin k → ℕ} {g : Fin l → ℕ}
    (I : Finset (Fin k ⊕ Fin l)) (hp : ∀i,Nat.Prime (slotVal f g i))
    (hinj : Function.Injective (slotVal f g)) :
    Squarefree (∏ j∈I,slotVal f g j) ∧
      (∏ j∈I,slotVal f g j).primeFactors.card = I.card := by
  classical
  let S := I.image (slotVal f g)
  have hS (p : ℕ) (hpS : p∈S) : Nat.Prime p := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hpS
    exact hp _
  have he : (∏ j∈I,slotVal f g j) = ∏p∈S,p := by
    unfold S
    rw [Finset.prod_image hinj.injOn]
  rw [he]
  refine ⟨primeProd_squarefree S hS,?_⟩
  rw [Nat.primeFactors_prod hS]
  change (I.image (slotVal f g)).card = I.card
  exact Finset.card_image_of_injective _ hinj

lemma slotSubset_erase_not_dvd {k l : ℕ} {f : Fin k → ℕ} {g : Fin l → ℕ}
    (I : Finset (Fin k ⊕ Fin l)) (i : Fin k ⊕ Fin l)
    (hp : ∀j,Nat.Prime (slotVal f g j))
    (hinj : Function.Injective (slotVal f g)) :
    ¬ slotVal f g i ∣ ∏ j∈I.erase i,slotVal f g j := by
  classical
  let J := I.erase i
  let S := J.image (slotVal f g)
  have hS (p : ℕ) (hpS : p∈S) : Nat.Prime p := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hpS
    exact hp _
  have he : (∏ j∈J,slotVal f g j) = ∏p∈S,p := by
    unfold S
    rw [Finset.prod_image hinj.injOn]
  change ¬ slotVal f g i ∣ ∏j∈J,slotVal f g j
  rw [he]
  intro hd
  have hs := primeProd_pos hS
  have hmem : slotVal f g i ∈ (∏p∈S,p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp _,hd,hs.ne'⟩
  rw [Nat.primeFactors_prod hS] at hmem
  obtain ⟨j,hj,hjval⟩ := mem_image.mp hmem
  have hji := hinj hjval
  exact (mem_erase.mp hj).1 hji

end BenkoskiErdos1974
