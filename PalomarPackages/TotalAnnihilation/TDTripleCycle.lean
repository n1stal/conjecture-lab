module
public import TDTriple

@[expose] public section

namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

def nextCycle {l : ℕ} (i : Fin (2*l)) : Fin (2*l) :=
  if h : i.val+1<2*l then ⟨i.val+1,h⟩ else ⟨0,by have := i.isLt; omega⟩

theorem nextCycle_ne {l:ℕ} (_hl:2≤l) (i:Fin (2*l)) : nextCycle i≠i := by
  intro h
  have e := congrArg Fin.val h
  unfold nextCycle at e
  split at e <;> simp at e; omega

theorem nextCycle_not_swap {l:ℕ} (hl:2≤l) (i:Fin (2*l)) : nextCycle (nextCycle i)≠i := by
  intro h
  have e := congrArg Fin.val h
  have hval (j:Fin (2*l)) : (nextCycle j).val = if j.val+1<2*l then j.val+1 else 0 := by
    unfold nextCycle
    split <;> simp
  rw [hval,hval] at e
  split at e <;> split at e <;> omega

theorem cycle_link_peel (S:Finset V) (A:Finset I) (H:I→Finset V)
    (hsub:∀i∈A,H i⊆S) (h3:∀i∈A,(H i).card=3)
    (hdeg:∀v, (inc A H v).card≤2)
    (l:ℕ) (hl:2≤l) (f:Fin (2*l)→I) (hf:Function.Injective f)
    (hmem:∀i,f i∈A) (hlink:∀i,∃v∈H (f i),v∈H (f (nextCycle i)))
    (hind : ∀ (B:Finset I), B.card<A.card → ∀S:Finset V, (∀i∈B,H i⊆S) →
      (∀i∈B,(H i).card=3) → TripleCover S B H) :
    TripleCover S A H := by
  classical
  choose g hg hgn using hlink
  have hp (i:Fin (2*l)) : f i ≠ f (nextCycle i) := fun h => nextCycle_ne hl i (hf h).symm
  have heq (i:Fin (2*l)) : inc A H (g i) = {f i,f (nextCycle i)} := by
    apply eq_of_subset_of_card_le
    · intro a ha
      -- first obtain reverse inclusion and exact cardinal.
      have hrev : ({f i,f (nextCycle i)}:Finset I) ⊆ inc A H (g i) := by
        intro b hb
        rcases mem_insert.mp hb with h|h
        · subst b
          exact mem_filter.mpr ⟨hmem _,hg _⟩
        · have e := mem_singleton.mp h
          subst b
          exact mem_filter.mpr ⟨hmem _,hgn _⟩
      have hc : ({f i,f (nextCycle i)}:Finset I).card=2 := card_pair (hp i)
      have hfull := eq_of_subset_of_card_le hrev (by rw [hc]; exact hdeg _)
      rwa [← hfull] at ha
    · rw [card_pair (hp i)]
      have hrev : ({f i,f (nextCycle i)}:Finset I) ⊆ inc A H (g i) := by
        intro b hb
        rcases mem_insert.mp hb with h|h
        · subst b
          exact mem_filter.mpr ⟨hmem _,hg _⟩
        · have e := mem_singleton.mp h
          subst b
          exact mem_filter.mpr ⟨hmem _,hgn _⟩
      have h := card_le_card hrev
      rwa [card_pair (hp i)] at h
  have hgInj : Function.Injective g := by
    intro i j he
    have hJ := heq j
    rw [← he,heq i] at hJ
    have hi : f i ∈ ({f j,f (nextCycle j)}:Finset I) := by rw [← hJ]; simp
    rcases mem_insert.mp hi with h|h
    · exact hf h
    · have hij := hf (mem_singleton.mp h)
      have hn : f (nextCycle i) ∈ ({f j,f (nextCycle j)}:Finset I) := by rw [← hJ]; simp
      rcases mem_insert.mp hn with he'|he'
      · have hji := hf he'
        exact (nextCycle_not_swap hl j (by rw [←hij,hji])).elim
      · have heq' := hf (mem_singleton.mp he')
        exact (nextCycle_ne hl i (heq'.trans hij.symm)).elim
  let J : Finset I := univ.image f
  let X : Finset V := univ.image g
  let even : Fin l → Fin (2*l) := fun i => ⟨2*i.val,by have := i.isLt; omega⟩
  let C : Finset V := univ.image (g ∘ even)
  have hJ : J.card=2*l := by simp [J,card_image_of_injective _ hf]
  have hX : X.card=2*l := by simp [X,card_image_of_injective _ hgInj]
  have hC : C.card≤l := by
    have h := card_image_le (s:=univ) (f:=g ∘ even)
    simpa [C] using h
  have hJS : J⊆A := by intro i hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hi; exact hmem _
  have hXS : X⊆S := by intro v hv; obtain ⟨j,_,rfl⟩ := mem_image.mp hv; exact hsub _ (hmem _) (hg _)
  have hCS : C⊆S := by intro v hv; obtain ⟨j,_,rfl⟩ := mem_image.mp hv; exact hsub _ (hmem _) (hg _)
  apply triple_peel_ind S A H hsub h3 X J C hXS hJS (card_pos.mp (by omega)) hCS _ _ _ hind
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    let k : Fin l := ⟨j.val/2,by have := j.isLt; omega⟩
    refine ⟨g (even k),mem_image.mpr ⟨k,mem_univ _,rfl⟩,?_⟩
    by_cases hj:j.val%2=0
    · have h : even k=j := Fin.ext (by dsimp [even,k]; omega)
      rw [h]
      exact hg _
    · have h : nextCycle (even k)=j := by
        apply Fin.ext
        unfold nextCycle
        have hv : (even k).val+1=j.val := by dsimp [even,k]; omega
        rw [dite_eq_left (by rw [hv]; exact j.isLt)]
        exact hv
      rw [←h]
      exact hgn _
  · intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    rw [heq]
    intro j hj
    rcases mem_insert.mp hj with hj|hj
    · rw [hj]; exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    · rw [mem_singleton.mp hj]; exact mem_image.mpr ⟨nextCycle i,mem_univ _,rfl⟩
  · omega

#print axioms cycle_link_peel
end TotalAnnihilation
