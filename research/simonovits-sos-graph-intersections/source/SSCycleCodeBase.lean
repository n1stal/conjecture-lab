module
public import SSUnionTemplateBase
@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

def cycleL (q : ℕ) : ℕ := 4*2^q
def cycleSlots (q : ℕ) : ℕ := 4096*cycleL q
def cycleN (q : ℕ) : ℕ := 2^(2*cycleL q)

def FourSeparated {N s : ℕ} (A : Fin N → Finset (Fin s)) : Prop :=
  ∀ (i : Fin N) (J : Finset (Fin N)), J.card≤4 → i∉J →
    ∃ x:Fin s, x∉A i ∧ ∀j∈J,x∈A j

noncomputable def commonCoordinates {N s : ℕ} (A : Fin N→Finset (Fin s))
    (J:Finset (Fin N)) : Finset (Fin s) := univ.filter (fun x=>∀j∈J,x∈A j)

@[simp] lemma mem_commonCoordinates {N s : ℕ} (A : Fin N→Finset (Fin s))
    (J : Finset (Fin N)) (x : Fin s) : x∈commonCoordinates A J ↔ ∀j∈J,x∈A j := by
  simp [commonCoordinates]

lemma commonCoordinates_injective {N s} {A : Fin N→Finset (Fin s)}
    {I J : Finset (Fin N)} (hA : FourSeparated A) (hI : I.card≤4) (hJ : J.card≤4)
    (h : commonCoordinates A I = commonCoordinates A J) : I=J := by
  have sub (S T : Finset (Fin N)) (hT : T.card≤4)
      (hst : commonCoordinates A S = commonCoordinates A T) : S ⊆ T := by
    intro i hi
    by_contra hn
    obtain ⟨x,hx,hc⟩ := hA i T hT hn
    apply hx
    have hxT := (mem_commonCoordinates A T x).2 hc
    rw [←hst] at hxT
    exact (mem_commonCoordinates A S x).1 hxT i hi
  exact Finset.Subset.antisymm (sub I J hJ h) (sub J I hI h.symm)

lemma commonCoordinates_union {N s} (A : Fin N→Finset (Fin s)) (I J : Finset (Fin N)) :
    commonCoordinates A (I∪J) = commonCoordinates A I ∩ commonCoordinates A J := by
  ext x
  simp only [mem_commonCoordinates,mem_inter,mem_union]
  constructor
  · intro h
    exact ⟨fun j hj=>h j (Or.inl hj),fun j hj=>h j (Or.inr hj)⟩
  · rintro ⟨hi,hj⟩ j (h|h)
    · exact hi j h
    · exact hj j h

lemma commonCoordinates_pair {N s} (A : Fin N→Finset (Fin s)) (i j : Fin N) :
    commonCoordinates A {i,j} = label A i j := by
  ext x
  simp [label]

lemma fourSeparated_injective {N s} {A : Fin N→Finset (Fin s)}
    (hA : FourSeparated A) : Function.Injective A := by
  intro i j he
  by_contra h
  obtain ⟨x,hni,hj⟩ := hA i {j} (by simp) (by simpa using h)
  apply hni
  rw [he]
  exact hj j (by simp)

end SSGraphIntersections.UnionCounterexample
