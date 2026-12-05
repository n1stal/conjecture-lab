module
public import SSCycleAtoms
public import SSCycleExceptional
public import SSCycleCodeBase

@[expose] public section
namespace SSGraphIntersections
namespace UnionCounterexample
open Finset
open scoped Classical

/-- The set of optional coordinates at a fixed injective bank of
cycle lengths, recovered directly from the actual pair intersection. -/
noncomputable def cycleOptions {n s:ℕ} (ell:Fin s→ℕ) (G H:Graph n) :
    Finset (Fin s) := univ.filter fun j=>(cycleAtomsAt (G∩H) (ell j)).card=2

@[simp] theorem mem_cycleOptions {n s:ℕ} (ell:Fin s→ℕ) (G H:Graph n)
    (j:Fin s) : j∈cycleOptions ell G H ↔ (cycleAtomsAt (G∩H) (ell j)).card=2 := by
  classical
  simp [cycleOptions]

theorem cycleOptions_symm {n s:ℕ} (ell:Fin s→ℕ) (G H:Graph n) :
    cycleOptions ell G H=cycleOptions ell H G := by
  rw [cycleOptions,cycleOptions,inter_comm G H]

private lemma two_inter_eq {α:Type} [DecidableEq α] {A B:Finset α}
    (hA:A.card≤2) (hB:B.card≤2) (h:(A∩B).card=2) : A=B ∧ A.card=2 := by
  have h1 : A∩B=A := Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
  have h2 : A∩B=B := Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
  exact ⟨h1.symm.trans h2,h1 ▸ h⟩

private lemma optional_three {n s:ℕ} (ell:Fin s→ℕ) {G H K:Graph n}
    (hG:∀ l,(cycleAtomsAt G l).card≤2) (hH:∀ l,(cycleAtomsAt H l).card≤2)
    (hK:∀ l,(cycleAtomsAt K l).card≤2) {j:Fin s}
    (h1:j∈cycleOptions ell G H) (h2:j∈cycleOptions ell G K) :
    j∈cycleOptions ell H K := by
  rw [mem_cycleOptions,cycleAtomsAt_inter] at h1 h2 ⊢
  obtain ⟨ha,hcard⟩:=two_inter_eq (hG _) (hH _) h1
  obtain ⟨hb,_⟩:=two_inter_eq (hG _) (hK _) h2
  rw [←ha,←hb,Finset.inter_self,hcard]

/-- The actual optional bits at distinct pair intersections satisfy the
triangle consistency required by the separated witness labels. -/
theorem cycleOptions_triangle {n s:ℕ} (ell:Fin s→ℕ) (G H K:Graph n)
    (hG:∀ l,(cycleAtomsAt G l).card≤2) (hH:∀ l,(cycleAtomsAt H l).card≤2)
    (hK:∀ l,(cycleAtomsAt K l).card≤2) :
    cycleOptions ell G H ∩ cycleOptions ell G K =
      cycleOptions ell G H ∩ cycleOptions ell H K ∧
    cycleOptions ell G H ∩ cycleOptions ell H K =
      cycleOptions ell G K ∩ cycleOptions ell H K := by
  constructor
  · ext j
    constructor
    · intro hj
      obtain ⟨ha,hb⟩:=mem_inter.mp hj
      exact mem_inter.mpr ⟨ha,optional_three ell hG hH hK ha hb⟩
    · intro hj
      obtain ⟨ha,hb⟩:=mem_inter.mp hj
      have hc:j∈cycleOptions ell H G := by rwa [cycleOptions_symm]
      exact mem_inter.mpr ⟨ha,optional_three ell hH hG hK hc hb⟩
  · ext j
    constructor
    · intro hj
      obtain ⟨ha,hb⟩:=mem_inter.mp hj
      have hc:j∈cycleOptions ell H G := by rwa [cycleOptions_symm]
      exact mem_inter.mpr ⟨optional_three ell hH hG hK hc hb,hb⟩
    · intro hj
      obtain ⟨ha,hb⟩:=mem_inter.mp hj
      have hc:j∈cycleOptions ell K G := by rwa [cycleOptions_symm]
      have hd:j∈cycleOptions ell K H := by rwa [cycleOptions_symm]
      exact mem_inter.mpr ⟨optional_three ell hK hG hH hc hd,hb⟩

end UnionCounterexample
end SSGraphIntersections
#print axioms SSGraphIntersections.UnionCounterexample.cycleOptions_triangle
