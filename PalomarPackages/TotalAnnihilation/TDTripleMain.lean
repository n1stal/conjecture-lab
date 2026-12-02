module
public import TDTripleCycle

@[expose] public section

namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

theorem inc_eq_pair (A:Finset I) (H:I→Finset V) (v:V) (i j:I)
    (hi:i∈inc A H v) (hj:j∈inc A H v) (hn:i≠j) (hd:(inc A H v).card≤2) :
    inc A H v={i,j} := by
  symm
  apply eq_of_subset_of_card_le
  · intro t ht
    rcases mem_insert.mp ht with ht|ht
    · simpa [ht] using hi
    · simpa [mem_singleton.mp ht] using hj
  · simpa [card_pair hn] using hd

theorem pair_peel (S:Finset V) (A:Finset I) (H:I→Finset V)
    (hsub:∀i∈A,H i⊆S) (h3:∀i∈A,(H i).card=3)
    (v w:V) (hn:v≠w) (hv:(inc A H v).card=2)
    (hw:(inc A H w).Nonempty) (hinc:inc A H w⊆inc A H v)
    (hind : ∀ (B:Finset I), B.card<A.card → ∀S:Finset V, (∀i∈B,H i⊆S) →
      (∀i∈B,(H i).card=3) → TripleCover S B H) :
    TripleCover S A H := by
  obtain ⟨i,hi⟩ := hw
  have hvi := mem_filter.mp (hinc hi)
  have hwi := mem_filter.mp hi
  have hvs := hsub i hvi.1 hvi.2
  have hws := hsub i hwi.1 hwi.2
  apply triple_peel_ind S A H hsub h3 {v,w} (inc A H v) {v} _
    (filter_subset _ _) (card_pos.mp (by omega)) (singleton_subset_iff.mpr hvs) _ _ _ hind
  · intro z hz
    rcases mem_insert.mp hz with e|e
    · rwa [e]
    · rwa [mem_singleton.mp e]
  · intro j hj
    exact ⟨v,mem_singleton_self _,(mem_filter.mp hj).2⟩
  · intro z hz
    rcases mem_insert.mp hz with e|e
    · simp [e]
    · simpa [mem_singleton.mp e] using hinc
  · simp [card_pair hn,hv]

theorem triple_cover (S:Finset V) (A:Finset I) (H:I→Finset V)
    (hsub:∀i∈A,H i⊆S) (h3:∀i∈A,(H i).card=3) : TripleCover S A H := by
  classical
  induction hA : A.card using Nat.strong_induction_on generalizing A S with
  | ind n ih =>
    have hind : ∀ (B:Finset I), B.card<A.card → ∀S:Finset V,
        (∀i∈B,H i⊆S) → (∀i∈B,(H i).card=3) → TripleCover S B H := by
      intro B hcard S' hs' h3'
      exact ih B.card (by omega) S' B hs' h3' rfl
    by_cases hE : A=∅
    · subst A
      exact ⟨∅,empty_subset _,by simp [Hits],by simp⟩
    have hne : A.Nonempty := nonempty_iff_ne_empty.mpr hE
    by_cases hbig : ∃ v,3≤(inc A H v).card
    · obtain ⟨v,hv⟩ := hbig
      exact degree_three_peel S A H hsub h3 v hv hind
    push Not at hbig
    have hd (v:V) : (inc A H v).card≤2 := by have := hbig v; omega
    by_cases hone : ∃ i∈A,∃ w∈H i,(inc A H w).card=1
    · obtain ⟨i,hi,w,hw,hwd⟩ := hone
      have hwi : i∈inc A H w := mem_filter.mpr ⟨hi,hw⟩
      have hsingle (v:V) (hv:v∈H i) (h1:(inc A H v).card=1) : inc A H v={i} := by
        apply eq_of_subset_of_card_le
        · intro a ha
          have hr : ({i}:Finset I) ⊆ inc A H v := singleton_subset_iff.mpr (mem_filter.mpr ⟨hi,hv⟩)
          have he := eq_of_subset_of_card_le hr (by simp [h1])
          rwa [←he] at ha
        · simp [h1]
      by_cases hpair : ∃ v∈H i,(inc A H v).card=2
      · obtain ⟨v,hv,hvd⟩ := hpair
        apply pair_peel S A H hsub h3 v w (by intro e; rw [e,hwd] at hvd; omega) hvd ⟨i,hwi⟩ _ hind
        rw [hsingle w hw hwd]
        exact singleton_subset_iff.mpr (mem_filter.mpr ⟨hi,hv⟩)
      · push Not at hpair
        apply triple_peel_ind S A H hsub h3 (H i) {i} {w} (hsub i hi)
          (singleton_subset_iff.mpr hi) (singleton_nonempty _) (singleton_subset_iff.mpr (hsub i hi hw)) _ _ _ hind
        · intro j hj
          exact ⟨w,mem_singleton_self _,by simpa [mem_singleton.mp hj] using hw⟩
        · intro v hv
          have hp := card_pos.mpr (show (inc A H v).Nonempty from ⟨i,mem_filter.mpr ⟨hi,hv⟩⟩)
          rw [hsingle v hv (by have := hd v; have := hpair v hv; omega)]
        · simp [h3 i hi]
    push Not at hone
    have htwo (i:I) (hi:i∈A) (v:V) (hv:v∈H i) : (inc A H v).card=2 := by
      have hp := card_pos.mpr (show (inc A H v).Nonempty from ⟨i,mem_filter.mpr ⟨hi,hv⟩⟩)
      have := hd v
      have := hone i hi v hv
      omega
    by_cases hdup : ∃ i∈A,∃j∈A,i≠j ∧ ∃v∈H i,∃w∈H i,v≠w ∧ v∈H j ∧ w∈H j
    · obtain ⟨i,hi,j,hj,hij,v,hvi,w,hwi,hvw,hvj,hwj⟩ := hdup
      have h1 := htwo i hi v hvi
      have h2 := htwo i hi w hwi
      have h1' := inc_eq_pair A H v i j (mem_filter.mpr ⟨hi,hvi⟩) (mem_filter.mpr ⟨hj,hvj⟩) hij (by omega)
      have h2' := inc_eq_pair A H w i j (mem_filter.mpr ⟨hi,hwi⟩) (mem_filter.mpr ⟨hj,hwj⟩) hij (by omega)
      apply pair_peel S A H hsub h3 v w hvw h1 ⟨i,mem_filter.mpr ⟨hi,hwi⟩⟩ _ hind
      simp [h1',h2']
    push Not at hdup
    let R := fun i j : I => i≠j ∧ ∃ v∈H i,v∈H j
    have hsym : ∀ i j,R i j→R j i := by
      intro i j h
      obtain ⟨hn,v,hvi,hvj⟩ := h
      exact ⟨hn.symm,v,hvj,hvi⟩
    have hirr : ∀i,¬R i i := by intro i h; exact h.1 rfl
    have hmin : ∀ i∈A,3≤(A.filter (R i)).card := by
      intro i hi
      have ho (v:↥(H i)) : ∃j∈A,R i j ∧ v.val∈H j := by
        have ht := htwo i hi v.val v.property
        have hv : i∈inc A H v.val := mem_filter.mpr ⟨hi,v.property⟩
        have hp : ((inc A H v.val).erase i).Nonempty := by
          apply card_pos.mp
          rw [card_erase_of_mem hv,ht]
          decide
        obtain ⟨j,hj⟩ := hp
        have hje := mem_erase.mp hj
        have hjm := mem_filter.mp hje.2
        exact ⟨j,hjm.1,⟨hje.1.symm,v.val,v.property,hjm.2⟩,hjm.2⟩
      choose j hj hjr hjv using ho
      have hinj : Function.Injective (fun v:↥(H i) => (⟨j v,mem_filter.mpr ⟨hj v,hjr v⟩⟩ : ↥(A.filter (R i)))) := by
        intro v w he
        apply Subtype.ext
        by_contra hn
        have heq : j v = j w := congrArg Subtype.val he
        exact hdup i hi (j v) (hj v) (hjr v).1 v.val v.property w.val w.property hn (hjv v) (by simpa [heq] using hjv w)
      have hc := Fintype.card_le_of_injective _ hinj
      simpa [h3 i hi] using hc
    obtain ⟨l,hl,f,hf,hm,hn,he⟩ := exists_even_cycle A R hsym hirr hne hmin
    apply cycle_link_peel S A H hsub h3 hd l hl f hf hm _ hind
    intro i
    have hR : R (f i) (f (nextCycle i)) := by
      unfold nextCycle
      split
      · exact hn i.val ‹i.val+1<2*l›
      · exact he i _ (by omega) rfl
    exact hR.2

#print axioms triple_cover
end TotalAnnihilation
