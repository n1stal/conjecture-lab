module
public import ActualCount
public import Mathlib.Combinatorics.Matroid.IndepAxioms
@[expose] public section
open Finset
namespace FerroniIndependence

def cls {a b c:ℕ} : Ground a b c → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def rankTwoIndep {a b c:ℕ} (I : Finset (Ground a b c)) : Prop :=
    I.card≤2 ∧ (I.image cls).card=I.card

theorem rankTwoIndep_empty (a b c:ℕ) : rankTwoIndep (∅:Finset (Ground a b c)) := by simp [rankTwoIndep]

theorem rankTwoIndep_subset {a b c:ℕ} {I J:Finset (Ground a b c)} (hJ:rankTwoIndep J) (hIJ:I⊆J) :
    rankTwoIndep I := by
  exact ⟨(card_le_card hIJ).trans hJ.1,card_image_of_injOn ((card_image_iff.mp hJ.2).mono hIJ)⟩

theorem rankTwoIndep_augment {a b c:ℕ} {I J:Finset (Ground a b c)}
    (hI:rankTwoIndep I) (hJ:rankTwoIndep J) (hcard:I.card<J.card) :
    ∃ e∈J,e∉I ∧ rankTwoIndep (insert e I) := by
  have hlt : (I.image cls).card<(J.image cls).card := by rw [hI.2,hJ.2]; exact hcard
  obtain ⟨v,hvJ,hvI⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨e,heJ,rfl⟩ := mem_image.mp hvJ
  have heI : e∉I := fun h => hvI (mem_image.mpr ⟨e,h,rfl⟩)
  refine ⟨e,heJ,heI,?_,?_⟩
  · rw [card_insert_of_notMem heI]; have := hJ.1; omega
  · rw [image_insert,card_insert_of_notMem hvI,card_insert_of_notMem heI,hI.2]

noncomputable def rankTwoMatroid (a b c:ℕ) : Matroid (Ground a b c) :=
    (IndepMatroid.ofFinset Set.univ rankTwoIndep (rankTwoIndep_empty a b c)
      (fun _ _ => rankTwoIndep_subset) (fun _ _ => rankTwoIndep_augment)
      (by intro; simp)).matroid

theorem rankTwoMatroid_indep (a b c:ℕ) (I:Finset (Ground a b c)) :
    (rankTwoMatroid a b c).Indep I ↔ rankTwoIndep I := by
  unfold rankTwoMatroid
  change (IndepMatroid.ofFinset Set.univ rankTwoIndep (rankTwoIndep_empty a b c)
      (fun _ _ => rankTwoIndep_subset) (fun _ _ => rankTwoIndep_augment)
      (by intro; simp)).Indep I ↔ rankTwoIndep I
  apply IndepMatroid.ofFinset_indep

def rankTwoRank {a b c:ℕ} (S:Finset (Ground a b c)) : ℕ := min 2 (S.image cls).card

theorem rankTwoRank_upper {a b c:ℕ} {I S:Finset (Ground a b c)} (hI:rankTwoIndep I) (hIS:I⊆S) :
    I.card≤rankTwoRank S := by
  unfold rankTwoRank
  apply le_min hI.1
  rw [← hI.2]
  exact card_le_card (image_subset_image hIS)

theorem rankTwoRank_attain {a b c:ℕ} (S:Finset (Ground a b c)) :
    ∃ I⊆S, rankTwoIndep I ∧ I.card=rankTwoRank S := by
  by_cases h : 1<(S.image cls).card
  · obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have hxy : x≠y := fun h => huv (congrArg cls h)
    refine ⟨{x,y},by simp only [insert_subset_iff, singleton_subset_iff, hx, hy, and_self],?_,?_⟩
    · simp [rankTwoIndep,card_insert_of_notMem,hxy,huv]
    · simp [rankTwoRank,card_insert_of_notMem,hxy,show 2≤(S.image cls).card by omega]
  · by_cases hz : (S.image cls).card=0
    · refine ⟨∅,empty_subset _,rankTwoIndep_empty _ _ _,?_⟩
      simp [rankTwoRank,hz]
    · have h1 : (S.image cls).card=1 := by omega
      obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0<(S.image cls).card)
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      refine ⟨{x},by simp [hx],?_,?_⟩
      · simp [rankTwoIndep]
      · simp [rankTwoRank,h1]

noncomputable def group (a b c:ℕ) (g:Fin 3) : Finset (Ground a b c) :=
    univ.filter fun i => cls i=g

theorem group_sum_A (a b c:ℕ) (f:Ground a b c→ℕ) :
    ∑ i∈group a b c 0,f i = sumGroundA f := by
  unfold group sumGroundA
  rw [sum_filter]
  simp [Fintype.sum_sum_type,cls]

theorem group_sum_B (a b c:ℕ) (f:Ground a b c→ℕ) :
    ∑ i∈group a b c 1,f i = sumGroundB f := by
  unfold group sumGroundB
  rw [sum_filter]
  simp [Fintype.sum_sum_type,cls]

theorem group_sum_C (a b c:ℕ) (f:Ground a b c→ℕ) :
    ∑ i∈group a b c 2,f i = sumGroundC f := by
  unfold group sumGroundC
  rw [sum_filter]
  simp [Fintype.sum_sum_type,cls]

theorem group_rank_le (a b c:ℕ) (g:Fin 3) : rankTwoRank (group a b c g)≤1 := by
  unfold rankTwoRank
  have hs : (group a b c g).image cls ⊆ {g} := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    simpa [group] using hx
  have hc := card_le_card hs
  simp at hc
  omega

/-- Literal rank inequalities of the rank-two matroid are exactly the class-sum
and total constraints used to count its dilated independence polytope. -/
theorem lattice_rank_inequalities (a b c q:ℕ) (f:Ground a b c→ℕ) :
  ((∑ i,f i)≤2*q ∧ sumGroundA f≤q ∧ sumGroundB f≤q ∧ sumGroundC f≤q) ↔
    ∀ S : Finset (Ground a b c), (∑ i∈S,f i)≤q*rankTwoRank S := by
  constructor
  · rintro ⟨ht,ha,hb,hc⟩ S
    by_cases hs : 2≤(S.image cls).card
    · rw [rankTwoRank,min_eq_left hs,mul_comm]
      exact (sum_le_sum_of_subset (subset_univ S)).trans ht
    · by_cases hz : (S.image cls).card=0
      · have he : S=∅ := by simpa using hz
        simp [he]
      · have h1 : (S.image cls).card=1 := by omega
        obtain ⟨g,hg⟩ := card_eq_one.mp h1
        have hsub : S⊆group a b c g := by
          intro i hi
          have hm := mem_image_of_mem cls hi
          rw [hg] at hm
          have hm' : cls i=g := mem_singleton.mp hm
          simp [group,hm']
        rw [rankTwoRank,h1]
        simp only [min_eq_right (by decide : 1≤(2:ℕ)),mul_one]
        have ht' : (∑ i∈S,f i)≤∑ i∈group a b c g,f i := sum_le_sum_of_subset hsub
        have hgval : g=0 ∨ g=1 ∨ g=2 := by omega
        rcases hgval with rfl|rfl|rfl
        · rw [group_sum_A] at ht'; exact ht'.trans ha
        · rw [group_sum_B] at ht'; exact ht'.trans hb
        · rw [group_sum_C] at ht'; exact ht'.trans hc
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · have hu := h univ
      have hr : rankTwoRank (univ:Finset (Ground a b c))≤2 := min_le_left _ _
      exact hu.trans (by rw [mul_comm 2 q]; exact Nat.mul_le_mul_left q hr)
    · have hg := h (group a b c 0)
      rw [group_sum_A] at hg
      exact hg.trans (by simpa using Nat.mul_le_mul_left q (group_rank_le a b c 0))
    · have hg := h (group a b c 1)
      rw [group_sum_B] at hg
      exact hg.trans (by simpa using Nat.mul_le_mul_left q (group_rank_le a b c 1))
    · have hg := h (group a b c 2)
      rw [group_sum_C] at hg
      exact hg.trans (by simpa using Nat.mul_le_mul_left q (group_rank_le a b c 2))

end FerroniIndependence
