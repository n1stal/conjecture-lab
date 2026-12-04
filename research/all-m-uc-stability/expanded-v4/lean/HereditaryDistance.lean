import HereditaryOrder
import HereditaryShiftComplete

/-! One-sided missing rows give the most economical true-set induction ledger.
Source-only pending replay. -/
namespace UCSizeStability.Hered
open Finset EcclesDimensionFree
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

theorem missing_symm {D G:Family α} (hc:D.card=G.card) :
    (D\G).card=(G\D).card := by
  have h:=card_sdiff_add_card_inter D G
  have k:=card_sdiff_add_card_inter G D
  rw [inter_comm G D] at k
  omega

theorem dual_missing {S:Finset α} {D G:Family α} (hG:support G S) :
    (dual S D\dual S G).card=(G\D).card := by
  classical
  have he: dual S D\dual S G=(G\D).image (fun A=>S\A) := by
    ext X
    constructor
    · intro hh
      obtain ⟨hm,hn⟩:=mem_sdiff.mp hh
      obtain ⟨hx,hD⟩:=mem_dual.mp hm
      have hg : S\X∈G := by
        by_contra h
        exact hn (mem_dual.mpr ⟨hx,h⟩)
      exact mem_image.mpr ⟨S\X,mem_sdiff.mpr ⟨hg,hD⟩,reflect_twice hx⟩
    · intro hh
      obtain ⟨A,ha,rfl⟩:=mem_image.mp hh
      obtain ⟨hg,hn⟩:=mem_sdiff.mp ha
      have htw:= reflect_twice (hG A hg)
      refine mem_sdiff.mpr ⟨mem_dual.mpr ⟨sdiff_subset,by rwa [htw]⟩,?_⟩
      intro hm
      have h:= (mem_dual.mp hm).2
      rw [htw] at h
      exact h hg
  rw [he,card_image_of_injOn]
  intro A ha B hb h
  simpa only [reflect_twice (hG A (mem_sdiff.mp ha).1),
    reflect_twice (hG B (mem_sdiff.mp hb).1)] using congrArg (fun T:Finset α=>S\T) h

theorem missing_restrict {D D₀ G G₀ : Family α} (hd:D₀⊆D) (hg:G₀⊆G) :
    (D\G).card≤D.card-D₀.card+(D₀\G₀).card := by
  have ht:=missing_triangle D D₀ G
  have hle : (D₀\G).card≤(D₀\G₀).card := by
    apply card_le_card
    intro A ha
    obtain ⟨hh,hn⟩:=mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨hh,fun h=>hn (hg h)⟩
  have hs:=card_sdiff_add_card_eq_card hd
  omega

theorem ordered_drop_head (l:List α) {x:α} (hx:x∉l) {m:ℕ} (hm:m≤2^l.length) :
    orderedColex (x::l) m=orderedColex l m := by
  apply Subset.antisymm _ (ordered_prepend l hx (le_refl m))
  intro A ha
  obtain ⟨hs,hh⟩:=mem_ordered.mp ha
  change orderCode l A+(if x∈A then 2^l.length else 0)<m at hh
  have hn : x∉A := by intro h; rw [ite_eq_left h] at hh; omega
  rw [ite_eq_right hn,add_zero] at hh
  refine mem_ordered.mpr ⟨?_,hh⟩
  intro i hi
  have he : i=x ∨ i∈l := List.mem_cons.mp (List.mem_toFinset.mp (hs hi))
  rcases he with rfl|ht
  · exact (hn hi).elim
  · exact List.mem_toFinset.mpr ht

def familyDistance (D G:Family α):ℕ := (D\G).card+(G\D).card

theorem distance_eq_double {D G:Family α} (hc:D.card=G.card) :
    familyDistance D G=2*(D\G).card := by
  unfold familyDistance
  rw [←missing_symm hc]
  omega


private theorem extend_extra (l:List α) (hn:l.Nodup) (R:Finset α)
    (hd:Disjoint R l.toFinset) (m:ℕ) :
    ∃ L:List α, L.Nodup ∧ L.toFinset=R∪l.toFinset ∧ orderedColex l m⊆orderedColex L m := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨l,hn,by simp,Subset.rfl⟩
  | @insert x R hx ih =>
    have hD:Disjoint R l.toFinset:=disjoint_left.mpr
      (fun i hR hL=>disjoint_left.mp hd (mem_insert_of_mem hR) hL)
    obtain ⟨L,hL,he,hh⟩:=ih hD
    have hxL : x∉L := by
      intro h
      have hm:=List.mem_toFinset.mpr h
      rw [he] at hm
      rcases mem_union.mp hm with r|s
      · exact hx r
      · exact disjoint_left.mp hd (mem_insert_self _ _) s
    refine ⟨x::L,List.nodup_cons.mpr ⟨hxL,hL⟩,?_,hh.trans (ordered_prepend L hxL (le_refl m))⟩
    rw [List.toFinset_cons,he,insert_union]

/-- Extend any ordering of a smaller support by the unused higher bits. -/
theorem extend_order (l:List α) (hn:l.Nodup) (J:Finset α) (hs:l.toFinset⊆J)
    {a b:ℕ}(hab:a≤b) :
    ∃ L:List α,L.Nodup ∧ L.toFinset=J ∧ orderedColex l a⊆orderedColex L b := by
  classical
  obtain ⟨L,hL,hset,he⟩:=extend_extra l hn (J\l.toFinset) sdiff_disjoint a
  rw [sdiff_union_of_subset hs] at hset
  exact ⟨L,hL,hset,he.trans (ordered_mono L hab)⟩

#print axioms extend_order
#print axioms dual_missing
#print axioms ordered_drop_head
end UCSizeStability.Hered
