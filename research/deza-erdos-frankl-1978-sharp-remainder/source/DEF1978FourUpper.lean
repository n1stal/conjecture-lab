module
public import DEF1978FourUpperCases

@[expose] public section
namespace DezaErdosFrankl1978

open Finset

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
theorem fourDistinct_cores_cover (F : Finset (Finset α)) (hu : Uniform 4 F)
    (hg : TripleGood ({2} : Finset ℕ) F) {D1 D2 : Finset α}
    (h1 : fourLarge F D1) (h2 : fourLarge (F \ fourStar F D1) D2) :
    D1 ≠ D2 ∧ F ⊆ fourStar F D1 ∪ fourStar F D2 := by
  classical
  have hne : D1 ≠ D2 := by
    intro he
    obtain ⟨B,hB,_⟩ := fourLarge_avoid h2 ∅ (by simp)
    obtain ⟨hR,hBD⟩ := mem_fourStar.mp hB
    obtain ⟨hBF,hBn⟩ := Finset.mem_sdiff.mp hR
    exact hBn (mem_fourStar.mpr ⟨hBF,by simpa [he] using hBD⟩)
  refine ⟨hne,?_⟩
  intro A hAF
  by_contra hmiss
  have hAD1 : ¬ D1 ⊆ A := fun h =>
    hmiss (Finset.mem_union.mpr (Or.inl (mem_fourStar.mpr ⟨hAF,h⟩)))
  have hAD2 : ¬ D2 ⊆ A := fun h =>
    hmiss (Finset.mem_union.mpr (Or.inr (mem_fourStar.mpr ⟨hAF,h⟩)))
  have hZ1 : (A ∪ D2).card ≤ 8 := (Finset.card_union_le A D2).trans (by
    rw [hu A hAF,h2.1]; decide)
  obtain ⟨B,hBs,hBav⟩ := fourLarge_avoid h1 (A ∪ D2) hZ1
  obtain ⟨hBF,hBD1⟩ := mem_fourStar.mp hBs
  have hBD2 : ¬ D2 ⊆ B := by
    intro hBD
    have hsub : D2 ⊆ D1 := by
      intro x hx
      by_contra hnx
      exact Finset.disjoint_left.mp hBav
        (Finset.mem_sdiff.mpr ⟨hBD hx,hnx⟩) (Finset.mem_union.mpr (Or.inr hx))
    have he : D2 = D1 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [h1.1,h2.1])
    exact hne he.symm
  have hZ2 : (A ∪ B).card ≤ 8 := (Finset.card_union_le A B).trans (by
    rw [hu A hAF,hu B hBF])
  obtain ⟨C,hCs,hCav⟩ := fourLarge_avoid h2 (A ∪ B) hZ2
  obtain ⟨hCR,hCD2⟩ := mem_fourStar.mp hCs
  have hCF := (Finset.mem_sdiff.mp hCR).1
  have hab : A ≠ B := fun he => hAD1 (by simpa [he] using hBD1)
  have hac : A ≠ C := fun he => hAD2 (by simpa [he] using hCD2)
  have hbc : B ≠ C := fun he => hBD2 (by simpa [he] using hCD2)
  rcases fourTriple F hg hAF hBF hCF hab hac hbc with h | h | h
  · exact (fourBad_of_avoid h1.1 hBD1 hAD1
      (hBav.mono_right Finset.subset_union_left) h).elim
  · exact (fourBad_of_avoid h2.1 hCD2 hAD2
      (hCav.mono_right Finset.subset_union_left) h).elim
  · exact (fourBad_of_avoid h2.1 hCD2 hBD2
      (hCav.mono_right Finset.subset_union_right) h).elim

theorem fourPetal_avoid_other {A D E : Finset α}
    (hD : D.card = 2) (hU : (D ∪ E).card = 3) (hDA : D ⊆ A)
    (hEA : ¬ E ⊆ A) : A \ D ⊆ Finset.univ \ (D ∪ E) := by
  intro x hx
  obtain ⟨hxA,hxD⟩ := Finset.mem_sdiff.mp hx
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hxU
  have hs : insert x D ⊆ D ∪ E := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hxU
    · exact Finset.mem_union.mpr (Or.inl hy)
  have he : insert x D = D ∪ E := Finset.eq_of_subset_of_card_le hs (by
    rw [Finset.card_insert_of_notMem hxD,hD,hU])
  apply hEA
  intro y hy
  have hmem : y ∈ insert x D := by rw [he]; exact Finset.mem_union.mpr (Or.inr hy)
  rcases Finset.mem_insert.mp hmem with rfl | hy
  · exact hxA
  · exact hDA hy

theorem fourTwoCores_bound (F : Finset (Finset α)) (hu : Uniform 4 F)
    (hg : TripleGood ({2} : Finset ℕ) F) {D1 D2 : Finset α}
    (h1 : fourLarge F D1) (h2 : fourLarge (F \ fourStar F D1) D2)
    (hn : 193 ≤ Fintype.card α) : F.card ≤ Fintype.card α - 1 := by
  classical
  obtain ⟨hne,hcover⟩ := fourDistinct_cores_cover F hu hg h1 h2
  let T1 := fourStar F D1
  let T2 := fourStar F D2
  let G1 := T1 \ T2
  let G2 := T2 \ T1
  let G12 := T1 ∩ T2
  let U := D1 ∪ D2
  have h1G : G1 ⊆ F \ T2 := by
    intro A hA
    obtain ⟨hAT,hnT⟩ := Finset.mem_sdiff.mp hA
    exact Finset.mem_sdiff.mpr ⟨fourStar_sub hAT,hnT⟩
  have h2G : G2 ⊆ F \ T1 := by
    intro A hA
    obtain ⟨hAT,hnT⟩ := Finset.mem_sdiff.mp hA
    exact Finset.mem_sdiff.mpr ⟨fourStar_sub hAT,hnT⟩
  have hf1 : G1 ⊆ F := h1G.trans Finset.sdiff_subset
  have hf2 : G2 ⊆ F := h2G.trans Finset.sdiff_subset
  have hf12 : G12 ⊆ F := Finset.inter_subset_left.trans fourStar_sub
  have h2F : fourLarge F D2 := fourLarge_mono Finset.sdiff_subset h2
  have hp1 : fourPairwise G1 :=
    fourPairwise_mono (fourResidual_pairwise F hu hg h2F) h1G
  have hp2 : fourPairwise G2 :=
    fourPairwise_mono (fourResidual_pairwise F hu hg h1) h2G
  have hc1 : ∀ A ∈ G1, D1 ⊆ A :=
    fun A hA => (mem_fourStar.mp (Finset.mem_sdiff.mp hA).1).2
  have hc2 : ∀ A ∈ G2, D2 ⊆ A :=
    fun A hA => (mem_fourStar.mp (Finset.mem_sdiff.mp hA).1).2
  have hn1 : ∀ A ∈ G1, ¬ D2 ⊆ A :=
    fun A hA h => (Finset.mem_sdiff.mp hA).2 (mem_fourStar.mpr ⟨hf1 hA,h⟩)
  have hn2 : ∀ A ∈ G2, ¬ D1 ⊆ A :=
    fun A hA h => (Finset.mem_sdiff.mp hA).2 (mem_fourStar.mpr ⟨hf2 hA,h⟩)
  have hc12 : ∀ A ∈ G12, U ⊆ A := by
    intro A hA x hx
    obtain ⟨hAT1,hAT2⟩ := Finset.mem_inter.mp hA
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (mem_fourStar.mp hAT1).2 hx
    · exact (mem_fourStar.mp hAT2).2 hx
  have hcov : F ⊆ G1 ∪ G2 ∪ G12 := by
    intro A hAF
    rcases Finset.mem_union.mp (hcover hAF) with ha | ha
    · by_cases hb : A ∈ T2
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨ha,hb⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inl (Finset.mem_sdiff.mpr ⟨ha,hb⟩))))
    · by_cases hb : A ∈ T1
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hb,ha⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inr (Finset.mem_sdiff.mpr ⟨ha,hb⟩))))
  have hF : F.card ≤ G1.card + G2.card + G12.card := by
    calc
      _ ≤ (G1 ∪ G2 ∪ G12).card := Finset.card_le_card hcov
      _ ≤ (G1 ∪ G2).card + G12.card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hI : (D1 ∩ D2).card ≤ 1 := by
    by_contra! h
    have he1 : D1 ∩ D2 = D1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h1.1]; omega)
    have he2 : D1 ∩ D2 = D2 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h2.1]; omega)
    exact hne (he1.symm.trans he2)
  have hUc : U.card = 3 ∨ U.card = 4 := by
    have he := Finset.card_union_add_card_inter D1 D2
    rw [h1.1,h2.1] at he
    change U.card + (D1 ∩ D2).card = 4 at he
    omega
  rcases hUc with hU | hU
  · have hG12 : G12.card ≤ 2 := by
      by_contra! h
      obtain ⟨A,B,C,hA,hB,hC,hAB,hAC,hBC⟩ := Finset.two_lt_card_iff.mp h
      have hb (X Y : Finset α) (hX : X ∈ G12) (hY : Y ∈ G12) :
          ¬ fourGood X Y := by
        intro hg'
        have hh := Finset.card_le_card (Finset.subset_inter (hc12 X hX) (hc12 Y hY))
        rw [hU] at hh
        unfold fourGood at hg'
        omega
      rcases fourTriple F hg (hf12 hA) (hf12 hB) (hf12 hC) hAB hAC hBC with hh | hh | hh
      · exact hb A B hA hB hh
      · exact hb A C hA hC hh
      · exact hb B C hB hC hh
    have hd1 : 2*G1.card ≤ (Finset.univ \ U : Finset α).card :=
      fourPacking G1 (fourUniform_mono hu hf1) hp1 h1.1 hc1
        (fun A hA => fourPetal_avoid_other h1.1 hU (hc1 A hA) (hn1 A hA))
    have hd2 : 2*G2.card ≤ (Finset.univ \ U : Finset α).card :=
      fourPacking G2 (fourUniform_mono hu hf2) hp2 h2.1 hc2
        (fun A hA => by
          have hh : (D2 ∪ D1).card = 3 := by
            simpa [U,Finset.union_comm] using hU
          simpa [U,Finset.union_comm] using
            (fourPetal_avoid_other h2.1 hh (hc2 A hA) (hn2 A hA)))
    rw [Finset.card_univ_sdiff,hU] at hd1 hd2
    omega
  · have hG12 : G12.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro A hA B hB
      have heA : U = A := Finset.eq_of_subset_of_card_le (hc12 A hA) (by
        rw [hU,hu A (hf12 hA)])
      have heB : U = B := Finset.eq_of_subset_of_card_le (hc12 B hB) (by
        rw [hU,hu B (hf12 hB)])
      exact heA.symm.trans heB
    have hd1 : 2*G1.card ≤ (Finset.univ \ D1 : Finset α).card :=
      fourPacking G1 (fourUniform_mono hu hf1) hp1 h1.1 hc1
        (fun _ _ x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩)
    have hd2 : 2*G2.card ≤ (Finset.univ \ D2 : Finset α).card :=
      fourPacking G2 (fourUniform_mono hu hf2) hp2 h2.1 hc2
        (fun _ _ x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩)
    rw [Finset.card_univ_sdiff,h1.1] at hd1
    rw [Finset.card_univ_sdiff,h2.1] at hd2
    omega

/-- Exact upper bound for the four-uniform two-intersection local triple condition. -/
theorem four_upper (F : Finset (Finset α)) (hu : Uniform 4 F)
    (hg : TripleGood ({2} : Finset ℕ) F) (hn : 193 ≤ Fintype.card α) :
    F.card ≤ Fintype.card α - 1 := by
  classical
  by_cases hL : ∃ D : Finset α, fourLarge F D
  · obtain ⟨D1,h1⟩ := hL
    let T := fourStar F D1
    let R := F \ T
    have hT : T ⊆ F := fourStar_sub
    have hR : R ⊆ F := Finset.sdiff_subset
    have hsum : R.card + T.card = F.card := Finset.card_sdiff_add_card_eq_card hT
    by_cases hL2 : ∃ D2 : Finset α, fourLarge R D2
    · obtain ⟨D2,h2⟩ := hL2
      exact fourTwoCores_bound F hu hg h1 h2 hn
    · have hRc : R.card ≤ 48 :=
        fourPairwise_small R (fourUniform_mono hu hR)
          (fourResidual_pairwise F hu hg h1) (fun D h => hL2 ⟨D,h⟩)
      by_cases hRN : R.Nonempty
      · obtain ⟨E,hE⟩ := hRN
        have hED : ¬ D1 ⊆ E := fun h =>
          (Finset.mem_sdiff.mp hE).2 (mem_fourStar.mpr ⟨hR hE,h⟩)
        have hTc : 2*T.card ≤ Fintype.card α - 2 + 16 :=
          fourStar_with_outside F hu hg h1.1 (hR hE) hED
        omega
      · have hRE : R=∅ := Finset.not_nonempty_iff_eq_empty.mp hRN
        have hRzero : R.card=0 := by rw [hRE]; simp
        have hTc : T.card ≤ Fintype.card α - 2 := fourStar_total F hu hg h1.1
        omega
  · have h := fourNoLarge_card F hu hg (fun D h => hL ⟨D,h⟩)
    omega

#print axioms four_upper

end DezaErdosFrankl1978
