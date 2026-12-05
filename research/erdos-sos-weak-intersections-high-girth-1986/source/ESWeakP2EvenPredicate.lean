module
public import ESWeakP2CycleBound
public import ESWeakP2Base

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Classical
variable {n : ℕ}

def EvenCycleIn (G : SimpleGraph (Fin n)) (y : Bits n) : Prop :=
  ∃ m : ℕ, 2≤m ∧ ∃ a b : Fin m → Fin n,
    CycPair G a b ∧ (∀ i, y (a i)=1) ∧ (∀ i, y (b i)=1)

/-- The selected sites on the pair of alternating sides of an actual cycle. -/
noncomputable def cycSites {m : ℕ} (a b : Fin m → Fin n) : Finset (Fin n) :=
  univ.image a ∪ univ.image b

theorem cycSites_forall_iff {m : ℕ} {a b : Fin m → Fin n} {y : Bits n} :
    (∀ i∈cycSites a b, y i=1) ↔ (∀i, y (a i)=1) ∧ (∀i, y (b i)=1) := by
  classical
  constructor
  · intro h
    exact ⟨fun i => h _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))),
           fun i => h _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))⟩
  · rintro ⟨ha,hb⟩ i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact ha j
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact hb j

theorem cycSites_prod {m : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin m→Fin n}
    (hab : CycPair G a b) (p : Fin n→ℚ) :
    (∏ i∈cycSites a b, p i) = cycleWeight p a * cycleWeight p b := by
  classical
  have hd : Disjoint (univ.image a) (univ.image b) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,he⟩ := mem_image.mp hj
    exact hab.2.2.1 u v he.symm
  unfold cycSites cycleWeight
  rw [prod_union hd, prod_image hab.1.injOn, prod_image hab.2.1.injOn]

theorem evenCycleIn_bounded {G : SimpleGraph (Fin n)} {y : Bits n} :
    EvenCycleIn G y ↔ ∃ m∈Ico 2 (n+1), ∃ a b : Fin m→Fin n,
      CycPair G a b ∧ ∀ i∈cycSites a b, y i=1 := by
  constructor
  · rintro ⟨m,hm,a,b,hab,ha,hb⟩
    have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective a hab.1
    exact ⟨m,mem_Ico.mpr ⟨hm,by omega⟩,a,b,hab,cycSites_forall_iff.mpr ⟨ha,hb⟩⟩
  · rintro ⟨m,hm,a,b,hab,h⟩
    exact ⟨m,(mem_Ico.mp hm).1,a,b,hab,cycSites_forall_iff.mp h⟩

end ErdosSos1986.P2
