module
public import DEF1978FourUpperBase

@[expose] public section
namespace DezaErdosFrankl1978

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

theorem fourStar_point_le_two (F : Finset (Finset α))
    (hg : TripleGood ({2} : Finset ℕ) F) {D : Finset α}
    (hD : D.card = 2) {x : α} (hx : x ∉ D) :
    ((fourStar F D).filter (fun A => x ∈ A)).card ≤ 2 := by
  by_contra! h
  obtain ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨hAs,hAx⟩ := Finset.mem_filter.mp hA
  obtain ⟨hBs,hBx⟩ := Finset.mem_filter.mp hB
  obtain ⟨hCs,hCx⟩ := Finset.mem_filter.mp hC
  obtain ⟨hAF,hAD⟩ := mem_fourStar.mp hAs
  obtain ⟨hBF,hBD⟩ := mem_fourStar.mp hBs
  obtain ⟨hCF,hCD⟩ := mem_fourStar.mp hCs
  have bad (U V : Finset α) (hu : D ⊆ U) (hv : D ⊆ V)
      (hxu : x ∈ U) (hxv : x ∈ V) : ¬ fourGood U V := by
    intro hUV
    have hmem := Finset.mem_inter.mpr ⟨hxu,hxv⟩
    rw [fourGood_inter_eq hD hu hv hUV] at hmem
    exact hx hmem
  rcases fourTriple F hg hAF hBF hCF hAB hAC hBC with h' | h' | h'
  · exact bad A B hAD hBD hAx hBx h'
  · exact bad A C hAD hCD hAx hCx h'
  · exact bad B C hBD hCD hBx hCx h'

theorem fourPetal_card {F : Finset (Finset α)} (hu : Uniform 4 F)
    {D A : Finset α} (hD : D.card = 2) (hA : A ∈ fourStar F D) :
    (A \ D).card = 2 := by
  obtain ⟨hAF,hAD⟩ := mem_fourStar.mp hA
  rw [Finset.card_sdiff_of_subset hAD, hu A hAF, hD]

/-- At most three rows meet the two-point petal of a given star row. -/
theorem fourTouch_card_le_three (F : Finset (Finset α))
    (hu : Uniform 4 F) (hg : TripleGood ({2} : Finset ℕ) F) {D B : Finset α}
    (hD : D.card = 2) (hB : B ∈ fourStar F D) :
    ((fourStar F D).filter
      (fun A => ((A \ D) ∩ (B \ D)).Nonempty)).card ≤ 3 := by
  classical
  obtain ⟨x,y,_hxy,hxyP⟩ := Finset.card_eq_two.mp (fourPetal_card hu hD hB)
  have hx : x ∈ B \ D := by rw [hxyP]; simp
  have hy : y ∈ B \ D := by rw [hxyP]; simp
  let X := (fourStar F D).filter (fun A => x ∈ A)
  let Y := (fourStar F D).filter (fun A => y ∈ A)
  have hX : X.card ≤ 2 := fourStar_point_le_two F hg hD (Finset.mem_sdiff.mp hx).2
  have hY : Y.card ≤ 2 := fourStar_point_le_two F hg hD (Finset.mem_sdiff.mp hy).2
  have hBXY : B ∈ X ∩ Y := by
    simp only [X,Y,Finset.mem_inter,Finset.mem_filter]
    exact ⟨⟨hB,(Finset.mem_sdiff.mp hx).1⟩,hB,(Finset.mem_sdiff.mp hy).1⟩
  have hI : 1 ≤ (X ∩ Y).card :=
    Finset.card_pos.mpr ⟨B,hBXY⟩
  have hsub : (fourStar F D).filter
      (fun A => ((A \ D) ∩ (B \ D)).Nonempty) ⊆ X ∪ Y := by
    intro A hA
    obtain ⟨hAF,z,hz⟩ := Finset.mem_filter.mp hA
    obtain ⟨hz1,hz2⟩ := Finset.mem_inter.mp hz
    rw [hxyP] at hz2
    rcases Finset.mem_insert.mp hz2 with rfl | hz2
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
        ⟨hAF,(Finset.mem_sdiff.mp hz1).1⟩))
    · have hzy : z = y := Finset.mem_singleton.mp hz2
      subst z
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨hAF,(Finset.mem_sdiff.mp hz1).1⟩))
  have hU := Finset.card_union_add_card_inter X Y
  have hC := Finset.card_le_card hsub
  omega

theorem fourStar_small (F : Finset (Finset α)) (hu : Uniform 4 F)
    (hg : TripleGood ({2} : Finset ℕ) F) {D : Finset α} (hD : D.card = 2)
    (hsmall : ¬ fourLarge F D) : (fourStar F D).card ≤ 24 := by
  classical
  let T := fourStar F D
  let C := T.powerset.filter fourPairwise
  have hC : C.Nonempty := ⟨∅, by simp [C,fourPairwise]⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image C Finset.card hC
  have hSS : S ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hp : fourPairwise S := (Finset.mem_filter.mp hS).2
  have hs8 : S.card ≤ 8 := by
    by_contra! h
    exact hsmall ⟨hD,S,hSS,by omega,hp⟩
  let P (B : Finset α) := T.filter (fun A => ((A \ D) ∩ (B \ D)).Nonempty)
  have hcover : T ⊆ S.biUnion P := by
    intro A hA
    by_contra hmiss
    have hno (B : Finset α) (hB : B ∈ S) :
        ¬ ((A \ D) ∩ (B \ D)).Nonempty := by
      intro hnon
      exact hmiss (Finset.mem_biUnion.mpr ⟨B,hB,Finset.mem_filter.mpr ⟨hA,hnon⟩⟩)
    have haS : A ∉ S := by
      intro ha
      have hP : (A \ D).Nonempty := Finset.card_pos.mp (by
        have := fourPetal_card hu hD hA
        omega)
      exact hno A ha (by simpa using hP)
    have hnew : fourPairwise (insert A S) := by
      intro B hB C' hC' hne
      rcases Finset.mem_insert.mp hB with hBA | hBS
      · rcases Finset.mem_insert.mp hC' with hCA | hCS
        · exact (hne (hBA.trans hCA.symm)).elim
        · rw [hBA]
          exact fourGood_of_petals_disjoint hD
            (mem_fourStar.mp hA).2 (mem_fourStar.mp (hSS hCS)).2
            (by rw [Finset.disjoint_left]; intro x hx hy
                exact hno C' hCS ⟨x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩)
      · rcases Finset.mem_insert.mp hC' with hCA | hCS
        · rw [hCA]
          apply fourGood_symm
          exact fourGood_of_petals_disjoint hD
            (mem_fourStar.mp hA).2 (mem_fourStar.mp (hSS hBS)).2
            (by rw [Finset.disjoint_left]; intro x hx hy
                exact hno B hBS ⟨x,Finset.mem_inter.mpr ⟨hx,hy⟩⟩)
        · exact hp B hBS C' hCS hne
    have hin : insert A S ∈ C := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (by
        intro B hB
        rcases Finset.mem_insert.mp hB with rfl | hB
        · exact hA
        · exact hSS hB),hnew⟩
    have hm := hmax (insert A S) hin
    rw [Finset.card_insert_of_notMem haS] at hm
    omega
  have hT : T.card ≤ S.card * 3 := fourCard_cover T S P 3 hcover
    (fun B hB => fourTouch_card_le_three F hu hg hD (hSS hB))
  exact hT.trans (by omega)

theorem fourPairwise_small (F : Finset (Finset α)) (hu : Uniform 4 F)
    (hp : fourPairwise F) (hsmall : ∀ D : Finset α, ¬ fourLarge F D) :
    F.card ≤ 48 := by
  classical
  by_cases hF : F.Nonempty
  · obtain ⟨A,hA⟩ := hF
    have hc : F ⊆ (A.powersetCard 2).biUnion (fourStar F) := by
      intro B hB
      by_cases hBA : B=A
      · exact fourCover_good (hu A hA) hB (Or.inl hBA)
      · exact fourCover_good (hu A hA) hB (Or.inr (hp A hA B hB (Ne.symm hBA)))
    have hb : ∀ D ∈ A.powersetCard 2, (fourStar F D).card ≤ 8 := by
      intro D hD
      by_contra! h
      exact hsmall D ⟨(Finset.mem_powersetCard.mp hD).2,
        fourStar F D,Finset.Subset.rfl,by omega,
        fourPairwise_mono hp fourStar_sub⟩
    have hcount := fourCard_cover F (A.powersetCard 2) (fourStar F) 8 hc hb
    rw [Finset.card_powersetCard,hu A hA] at hcount
    change F.card ≤ 6*8 at hcount
    omega
  · have hE : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp [hE]

/-- Nine disjoint petals avoid any set containing at most eight points. -/
theorem fourLarge_avoid {F : Finset (Finset α)} {D : Finset α}
    (hL : fourLarge F D) (Z : Finset α) (hZ : Z.card ≤ 8) :
    ∃ A ∈ fourStar F D, Disjoint (A \ D) Z := by
  classical
  obtain ⟨hD,S,hSS,hS9,hp⟩ := hL
  by_contra! h
  have hi : ∀ A : {A // A ∈ S}, ∃ x : α, x ∈ (A.val \ D) ∧ x ∈ Z := by
    intro A
    have hnd := h A.val (hSS A.property)
    by_contra! hn
    exact hnd (by rw [Finset.disjoint_left]; exact hn)
  let f (A : {A // A ∈ S}) : {x // x ∈ Z} :=
    ⟨Classical.choose (hi A),(Classical.choose_spec (hi A)).2⟩
  have hf : Function.Injective f := by
    intro A B he
    apply Subtype.ext
    by_contra hne
    have hdis := fourPetals_disjoint hD
      (mem_fourStar.mp (hSS A.property)).2
      (mem_fourStar.mp (hSS B.property)).2
      (hp A.val A.property B.val B.property hne)
    have hxy : Classical.choose (hi A) = Classical.choose (hi B) :=
      congrArg Subtype.val he
    exact Finset.disjoint_left.mp hdis
      (Classical.choose_spec (hi A)).1
      (by rw [hxy]; exact (Classical.choose_spec (hi B)).1)
  have hle : S.card ≤ Z.card := Finset.card_le_card_of_injective hf
  omega

end DezaErdosFrankl1978
