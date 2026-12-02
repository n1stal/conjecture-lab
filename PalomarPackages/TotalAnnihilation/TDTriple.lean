module
public import TDEvenCycle

@[expose] public section

namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

def Hits (A : Finset I) (H : I → Finset V) (T : Finset V) : Prop :=
  ∀ i∈A, ∃ v∈T, v∈H i

def TripleCover (S : Finset V) (A : Finset I) (H : I → Finset V) : Prop :=
  ∃ T : Finset V, T⊆S ∧ Hits A H T ∧ 4*T.card ≤ S.card+A.card

def inc (A : Finset I) (H : I → Finset V) (v : V) : Finset I :=
  A.filter (fun i => v∈H i)

theorem triple_peel (S : Finset V) (A : Finset I) (H : I → Finset V)
    (_hsub : ∀i∈A,H i⊆S)
    (X : Finset V) (J : Finset I) (C : Finset V)
    (hx:X⊆S) (hj:J⊆A) (hc:C⊆S) (hh:Hits J H C)
    (_hdis : ∀v∈X, inc A H v ⊆ J)
    (hcost : 4*C.card ≤ X.card+J.card)
    (hind : TripleCover (S\X) (A\J) H) :
    TripleCover S A H := by
  obtain ⟨T,ht,hhT,hcostT⟩ := hind
  refine ⟨C∪T,union_subset hc (ht.trans sdiff_subset),?_,?_⟩
  · intro i hi
    by_cases hij:i∈J
    · obtain ⟨v,hv,hvi⟩ := hh i hij
      exact ⟨v,mem_union_left _ hv,hvi⟩
    · obtain ⟨v,hv,hvi⟩ := hhT i (mem_sdiff.mpr ⟨hi,hij⟩)
      exact ⟨v,mem_union_right _ hv,hvi⟩
  · have hct := card_union_le C T
    have h1 := card_sdiff_add_card_eq_card hx
    have h2 := card_sdiff_add_card_eq_card hj
    omega

theorem peel_remaining (S : Finset V) (A : Finset I) (H : I → Finset V)
    (hsub : ∀i∈A,H i⊆S) (X : Finset V) (J : Finset I)
    (hdis : ∀v∈X,inc A H v⊆J) :
    ∀ i∈A\J,H i⊆S\X := by
  intro i hi v hv
  refine mem_sdiff.mpr ⟨hsub i (mem_sdiff.mp hi).1 hv,?_⟩
  intro hvx
  exact (mem_sdiff.mp hi).2 ((hdis v hvx) (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hv⟩))

theorem triple_peel_ind (S : Finset V) (A : Finset I) (H : I → Finset V)
    (hsub : ∀i∈A,H i⊆S) (h3:∀i∈A,(H i).card=3)
    (X : Finset V) (J : Finset I) (C : Finset V)
    (hx:X⊆S) (hj:J⊆A) (hjne:J.Nonempty) (hc:C⊆S) (hh:Hits J H C)
    (hdis : ∀v∈X, inc A H v ⊆ J)
    (hcost : 4*C.card ≤ X.card+J.card)
    (hind : ∀ (B:Finset I), B.card<A.card → ∀S:Finset V, (∀i∈B,H i⊆S) →
      (∀i∈B,(H i).card=3) → TripleCover S B H) :
    TripleCover S A H := by
  apply triple_peel S A H hsub X J C hx hj hc hh hdis hcost
  apply hind (A\J)
  · have h := card_sdiff_add_card_eq_card hj
    have hjp := card_pos.mpr hjne
    omega
  · exact peel_remaining S A H hsub X J hdis
  · intro i hi
    exact h3 i (mem_sdiff.mp hi).1

theorem degree_three_peel (S : Finset V) (A : Finset I) (H : I → Finset V)
    (hsub : ∀i∈A,H i⊆S) (h3:∀i∈A,(H i).card=3)
    (v:V) (hv:3≤(inc A H v).card)
    (hind : ∀ (B:Finset I), B.card<A.card → ∀S:Finset V, (∀i∈B,H i⊆S) →
      (∀i∈B,(H i).card=3) → TripleCover S B H) :
    TripleCover S A H := by
  have hp : (inc A H v).Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := hp
  have he := mem_filter.mp hi
  have hs := hsub i he.1 he.2
  apply triple_peel_ind S A H hsub h3 {v} (inc A H v) {v}
    (singleton_subset_iff.mpr hs) (filter_subset _ _) ⟨i,hi⟩ (singleton_subset_iff.mpr hs) _ _ _ hind
  · intro j hj
    exact ⟨v,mem_singleton_self _,(mem_filter.mp hj).2⟩
  · intro w hw
    rw [mem_singleton.mp hw]
  · simp only [card_singleton]
    omega

#print axioms triple_peel_ind
#print axioms degree_three_peel
end TotalAnnihilation
