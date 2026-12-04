import UCSizeRootRelabel

/-! Genuine canonical union-closed minimizer, not merely a weight surrogate.
Source-only until the guarded replay. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability
open Finset EcclesDimensionFree EcclesDimensionFree.Elem Hered
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α]

theorem orderCode_mono (l : List α) {A B : Finset α} (h : A⊆B) :
    orderCode l A≤orderCode l B := by
  induction l with
  | nil => simp [orderCode]
  | cons x l ih =>
    change orderCode l A+(if x∈A then 2^l.length else 0)≤
      orderCode l B+(if x∈B then 2^l.length else 0)
    by_cases ha:x∈A
    · simp [ha,h ha,ih]
    · by_cases hb:x∈B
      · simp only [ha,hb,ite_true,ite_false,Nat.add_zero]
        exact ih.trans (Nat.le_add_right _ _)
      · simpa only [ha,hb,ite_false,Nat.add_zero] using ih

theorem ordered_lower (l : List α) (t : ℕ) : IsLower (orderedColex l t) := by
  intro A ha X hx
  obtain ⟨hs,hc⟩ := mem_ordered.mp ha
  exact mem_ordered.mpr ⟨hx.trans hs,(orderCode_mono l hx).trans_lt hc⟩

theorem cone_weight {x : α} {H : Family α} (h : ∀ A∈H,x∉A) :
    weight (rootCone x H)=weight H+H.card := by
  unfold rootCone weight
  rw [Finset.sum_image]
  · have hh : (∑ A∈H,(insert x A).card)=∑ A∈H,(A.card+1) := by
      apply Finset.sum_congr rfl
      intro A ha
      exact Finset.card_insert_of_notMem (h A ha)
    rw [hh,Finset.sum_add_distrib]
    simp
  · intro A ha B hb e
    simpa [Finset.erase_insert (h A ha),Finset.erase_insert (h B hb)] using
      congrArg (fun T:Finset α=>T.erase x) e

def canonical (J : Finset α) (x : α) (l : List α) (t : ℕ) : Family α :=
  J.powerset\rootCone x (orderedColex l t)

theorem ordered_avoids_root {J : Finset α} {x : α} {l : List α} {t : ℕ}
    (hl : l.toFinset=J.erase x) : ∀ A∈orderedColex l t,x∉A := by
  intro A hA hxA
  have hs := (mem_ordered.mp hA).1
  rw [hl] at hs
  exact (Finset.mem_erase.mp (hs hxA)).1 rfl

theorem canonical_support (J : Finset α) (x : α) (l : List α) (t : ℕ) :
    support (canonical J x l t) J := fun _ h =>
  Finset.mem_powerset.mp (Finset.mem_sdiff.mp h).1

theorem cone_in_cube {J : Finset α} {x : α} {l : List α} {t : ℕ}
    (hx : x∈J) (hl : l.toFinset=J.erase x) :
    rootCone x (orderedColex l t)⊆J.powerset := by
  intro A hA
  obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
  have hsub := (mem_ordered.mp hB).1
  rw [hl] at hsub
  exact Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
    ⟨hx,hsub.trans (Finset.erase_subset _ _)⟩)

theorem canonical_unionClosed (J : Finset α) (x : α) (l : List α) (t : ℕ)
    (hl : l.toFinset=J.erase x) : FalgasRavry.UnionClosed (canonical J x l t) := by
  intro A hA B hB
  obtain ⟨hAs,hAn⟩ := Finset.mem_sdiff.mp hA
  obtain ⟨hBs,hBn⟩ := Finset.mem_sdiff.mp hB
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mpr
    (Finset.union_subset (Finset.mem_powerset.mp hAs) (Finset.mem_powerset.mp hBs)),?_⟩
  intro hC
  obtain ⟨T,hT,hEq⟩ := Finset.mem_image.mp hC
  have hxC : x∈A∪B := hEq ▸ Finset.mem_insert_self _ _
  have ht : (A∪B).erase x=T := by
    rw [←hEq,Finset.erase_insert (ordered_avoids_root hl T hT)]
  have hroot : ∀ S : Finset α, S⊆A∪B → x∈S → S∈rootCone x (orderedColex l t) := by
    intro S hs hxS
    have hsub : S.erase x⊆T := by
      rw [←ht]
      intro y hy
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,hs (Finset.mem_erase.mp hy).2⟩
    exact Finset.mem_image.mpr ⟨S.erase x,ordered_lower l t T hT _ hsub,
      Finset.insert_erase hxS⟩
  rcases Finset.mem_union.mp hxC with hxA | hxB
  · exact hAn (hroot A Finset.subset_union_left hxA)
  · exact hBn (hroot B Finset.subset_union_right hxB)

theorem cube_weight_ordered (J : Finset α) : weight J.powerset = W (2^J.card) := by
  classical
  let l := J.toList
  have hn : l.Nodup := Finset.nodup_toList _
  have hl : l.toFinset=J := Finset.toList_toFinset _
  have hlen : l.length=J.card := by rw [←List.toFinset_card_of_nodup hn,hl]
  have he : orderedColex l (2^J.card)=J.powerset := by
    ext A
    rw [mem_ordered,Finset.mem_powerset,hl]
    constructor
    · exact And.left
    · intro h
      exact ⟨h,by rw [←hlen];exact orderCode_lt l A⟩
  rw [←he]
  exact ordered_weight l _ hn (by rw [hlen])

/-- Literal cardinal and weight identity for the actual canonical
complement of a rooted colex cone. The additive formula avoids natural
subtraction and is valid including t=0. -/
theorem canonical_card_weight (J : Finset α) (x : α) (l : List α) (t : ℕ)
    (hx : x∈J) (hn : l.Nodup) (hl : l.toFinset=J.erase x)
    (ht : t≤2^(J.erase x).card) :
    let F := canonical J x l t
    F.card+t=2^J.card ∧ weight F+W F.card+2^J.card=(J.card+1)*F.card := by
  classical
  let F := canonical J x l t
  let H := orderedColex l t
  let C := rootCone x H
  have hlen : l.length=(J.erase x).card := by rw [←List.toFinset_card_of_nodup hn,hl]
  have hcap : t≤2^l.length := by rw [hlen];exact ht
  have hHc : H.card=t := ordered_card l t hn hcap
  have hHw : weight H=W t := ordered_weight l t hn hcap
  have hc : C.card=t := (cone_card (ordered_avoids_root hl)).trans hHc
  have hw : weight C=W t+t := by rw [cone_weight (ordered_avoids_root hl),hHc,hHw]
  have hs : C⊆J.powerset := cone_in_cube hx hl
  have hFc : F.card+C.card=2^J.card := by
    change (J.powerset\C).card+C.card=2^J.card
    rw [Finset.card_sdiff_add_card_eq_card hs,Finset.card_powerset]
  have hFw : weight F+weight C=weight J.powerset := Finset.sum_sdiff hs
  rw [hc] at hFc
  rw [hw,cube_weight_ordered] at hFw
  have hW := W_reflect J.card t (by omega)
  rw [show 2^J.card-t=F.card by omega] at hW
  have hP := W_pow J.card
  have hmul : J.card*F.card+J.card*t=J.card*2^J.card := by rw [←Nat.mul_add,hFc]
  refine ⟨hFc,?_⟩
  change weight F+W F.card+2^J.card=(J.card+1)*F.card
  rw [Nat.add_mul,Nat.one_mul]
  omega

#print axioms canonical_unionClosed
#print axioms canonical_card_weight
end
end UCSizeStability

