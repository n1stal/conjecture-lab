module
public import DEF1978FourUpperSunflower

@[expose] public section
namespace DezaErdosFrankl1978

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

theorem fourNoLarge_card (F : Finset (Finset α)) (hu : Uniform 4 F)
    (hg : TripleGood ({2} : Finset ℕ) F)
    (hs : ∀ D : Finset α, ¬ fourLarge F D) :
    F.card ≤ 192 := by
  classical
  by_cases hF : F.Nonempty
  · obtain ⟨A,hA⟩ := hF
    let G := F.filter (fun B => B = A ∨ fourGood A B)
    let R := F \ G
    have hG : G ⊆ F := Finset.filter_subset _ _
    have hR : R ⊆ F := Finset.sdiff_subset
    have hcover : G ⊆ (A.powersetCard 2).biUnion (fourStar F) := by
      intro B hB
      obtain ⟨hBF,hBG⟩ := Finset.mem_filter.mp hB
      exact fourCover_good (hu A hA) hBF hBG
    have hb : ∀ D ∈ A.powersetCard 2, (fourStar F D).card ≤ 24 :=
      fun D hD => fourStar_small F hu hg (Finset.mem_powersetCard.mp hD).2 (hs D)
    have hGc := fourCard_cover G (A.powersetCard 2) (fourStar F) 24 hcover hb
    rw [Finset.card_powersetCard,hu A hA] at hGc
    change G.card ≤ 6*24 at hGc
    have hrbad (B : Finset α) (hB : B ∈ R) : B ≠ A ∧ ¬ fourGood A B := by
      have hBG := (Finset.mem_sdiff.mp hB).2
      constructor
      · intro he
        exact hBG (Finset.mem_filter.mpr ⟨hR hB,Or.inl he⟩)
      · intro he
        exact hBG (Finset.mem_filter.mpr ⟨hR hB,Or.inr he⟩)
    have hp : fourPairwise R := by
      intro B hB C hC hBC
      rcases fourTriple F hg hA (hR hB) (hR hC)
        (Ne.symm (hrbad B hB).1) (Ne.symm (hrbad C hC).1) hBC with h | h | h
      · exact ((hrbad B hB).2 h).elim
      · exact ((hrbad C hC).2 h).elim
      · exact h
    have hRc := fourPairwise_small R (fourUniform_mono hu hR) hp
      (fun D h => hs D (fourLarge_mono hR h))
    have hsum : R.card + G.card = F.card := Finset.card_sdiff_add_card_eq_card hG
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hF]

/-- Rows outside the core of a large sunflower are pairwise good. -/
theorem fourResidual_pairwise (F : Finset (Finset α)) (hu : Uniform 4 F)
    (hg : TripleGood ({2} : Finset ℕ) F) {D : Finset α}
    (hL : fourLarge F D) :
    fourPairwise (F \ fourStar F D) := by
  intro A hA B hB hAB
  obtain ⟨hAF,hAs⟩ := Finset.mem_sdiff.mp hA
  obtain ⟨hBF,hBs⟩ := Finset.mem_sdiff.mp hB
  have hAD : ¬ D ⊆ A := fun h => hAs (mem_fourStar.mpr ⟨hAF,h⟩)
  have hBD : ¬ D ⊆ B := fun h => hBs (mem_fourStar.mpr ⟨hBF,h⟩)
  have hZ : (A ∪ B).card ≤ 8 := (Finset.card_union_le A B).trans (by
    rw [hu A hAF,hu B hBF])
  obtain ⟨C,hCs,hav⟩ := fourLarge_avoid hL (A ∪ B) hZ
  obtain ⟨hCF,hCD⟩ := mem_fourStar.mp hCs
  have hAC : A ≠ C := fun he => hAD (by simpa [he] using hCD)
  have hBC : B ≠ C := fun he => hBD (by simpa [he] using hCD)
  have ha : Disjoint (C \ D) A :=
    hav.mono_right Finset.subset_union_left
  have hb : Disjoint (C \ D) B :=
    hav.mono_right Finset.subset_union_right
  rcases fourTriple F hg hAF hBF hCF hAB hAC hBC with h | h | h
  · exact h
  · exact (fourBad_of_avoid hL.1 hCD hAD ha h).elim
  · exact (fourBad_of_avoid hL.1 hCD hBD hb h).elim

/-- Pairwise-good star rows have pairwise disjoint two-point petals. -/
theorem fourPacking (F : Finset (Finset α)) (hu : Uniform 4 F)
    (hp : fourPairwise F) {D U : Finset α} (hD : D.card = 2)
    (hc : ∀ A ∈ F, D ⊆ A) (ht : ∀ A ∈ F, A \ D ⊆ U) :
    2 * F.card ≤ U.card := by
  classical
  have hdis : (F : Set (Finset α)).PairwiseDisjoint (fun A => A \ D) := by
    intro A hA B hB hne
    exact fourPetals_disjoint hD (hc A hA) (hc B hB) (hp A hA B hB hne)
  have hU : F.biUnion (fun A => A \ D) ⊆ U := by
    intro x hx
    obtain ⟨A,hA,hx⟩ := Finset.mem_biUnion.mp hx
    exact ht A hA hx
  have hs : (∑ A ∈ F,(A \ D).card) = 2 * F.card := by
    calc
      _ = ∑ _A ∈ F, (2:ℕ) := Finset.sum_congr rfl (fun A hA => by
        rw [Finset.card_sdiff_of_subset (hc A hA),hu A hA,hD])
      _ = 2 * F.card := by simp [Nat.mul_comm]
  have he := Finset.card_biUnion hdis
  rw [hs] at he
  exact he.symm.le.trans (Finset.card_le_card hU)

variable [Fintype α]

/-- Maximum point degree two in a petal graph gives at most n−2 rows. -/
theorem fourStar_total (F : Finset (Finset α)) (hu : Uniform 4 F)
    (hg : TripleGood ({2} : Finset ℕ) F) {D : Finset α} (hD : D.card = 2) :
    (fourStar F D).card ≤ Fintype.card α - 2 := by
  classical
  let T := fourStar F D
  let U : Finset α := Finset.univ \ D
  have hP (A : Finset α) :
      A \ D = U.filter (fun x => x ∈ A) := by ext x; simp [U,and_comm]
  have hsum1 : (∑ A ∈ T, ∑ x ∈ U, if x∈A then (1:ℕ) else 0) = 2*T.card := by
    calc
      _ = ∑ A ∈ T, (A \ D).card := Finset.sum_congr rfl (fun A _ => by
        rw [hP A,Finset.card_eq_sum_ones,Finset.sum_filter])
      _ = ∑ _A ∈ T, (2:ℕ) := Finset.sum_congr rfl
        (fun A hA => fourPetal_card hu hD hA)
      _ = 2*T.card := by simp [Nat.mul_comm]
  have hsum2 : (∑ x ∈ U,∑ A ∈ T, if x∈A then (1:ℕ) else 0) ≤ 2*U.card := by
    calc
      _ = ∑ x ∈ U,(T.filter (fun A => x ∈ A)).card :=
        Finset.sum_congr rfl (fun x _ => by rw [Finset.card_eq_sum_ones,Finset.sum_filter])
      _ ≤ ∑ _x ∈ U,(2:ℕ) := Finset.sum_le_sum (fun x hx =>
        fourStar_point_le_two F hg hD (Finset.mem_sdiff.mp hx).2)
      _ = 2*U.card := by simp [Nat.mul_comm]
  rw [Finset.sum_comm (s:=T) (t:=U)] at hsum1
  have h : T.card ≤ U.card := by omega
  simpa [T,U,Finset.card_univ_sdiff,hD] using h

theorem fourStar_with_outside (F : Finset (Finset α)) (hu : Uniform 4 F)
    (hg : TripleGood ({2} : Finset ℕ) F) {D E : Finset α}
    (hD : D.card = 2) (hE : E ∈ F) (hED : ¬ D ⊆ E) :
    2 * (fourStar F D).card ≤ Fintype.card α - 2 + 16 := by
  classical
  let T := fourStar F D
  let S := T.filter (fun A => Disjoint (A \ D) E)
  let Q := T \ S
  have hsT : S ⊆ T := Finset.filter_subset _ _
  have hp : fourPairwise S := by
    intro A hA B hB hAB
    obtain ⟨hAT,havA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hBT,havB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hAF,hAD⟩ := mem_fourStar.mp hAT
    obtain ⟨hBF,hBD⟩ := mem_fourStar.mp hBT
    have hAE : A ≠ E := fun he => hED (he ▸ hAD)
    have hBE : B ≠ E := fun he => hED (he ▸ hBD)
    rcases fourTriple F hg hAF hBF hE hAB hAE hBE with h | h | h
    · exact h
    · exact (fourBad_of_avoid hD hAD hED havA (fourGood_symm h)).elim
    · exact (fourBad_of_avoid hD hBD hED havB (fourGood_symm h)).elim
  have hs : 2*S.card ≤ (Finset.univ \ D : Finset α).card :=
    fourPacking S (fourUniform_mono hu (hsT.trans fourStar_sub)) hp hD
      (fun A hA => (mem_fourStar.mp (hsT hA)).2)
      (fun A _ x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hx).2⟩)
  have hq : Q.card ≤ 8 := by
    have hcov : Q ⊆ (E \ D).biUnion (fun x => T.filter (fun A => x∈A)) := by
      intro A hA
      obtain ⟨hAT,hAS⟩ := Finset.mem_sdiff.mp hA
      have hnd : ¬ Disjoint (A \ D) E := fun h =>
        hAS (Finset.mem_filter.mpr ⟨hAT,h⟩)
      obtain ⟨x,hx,hxE⟩ : ∃ x, x ∈ A \ D ∧ x∈E := by
        by_contra! hn
        exact hnd (by rw [Finset.disjoint_left]; exact hn)
      exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_sdiff.mpr
        ⟨hxE,(Finset.mem_sdiff.mp hx).2⟩,Finset.mem_filter.mpr
        ⟨hAT,(Finset.mem_sdiff.mp hx).1⟩⟩
    have h := fourCard_cover Q (E \ D) (fun x => T.filter (fun A => x∈A)) 2 hcov
      (fun x hx => fourStar_point_le_two F hg hD (Finset.mem_sdiff.mp hx).2)
    have hEd : (E \ D).card ≤ E.card := Finset.card_le_card Finset.sdiff_subset
    rw [hu E hE] at hEd
    omega
  have hsum : Q.card + S.card = T.card := Finset.card_sdiff_add_card_eq_card hsT
  rw [Finset.card_univ_sdiff,hD] at hs
  change 2*T.card ≤ Fintype.card α - 2 + 16
  omega

end DezaErdosFrankl1978
