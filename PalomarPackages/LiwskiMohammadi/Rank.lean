module
public import Witness
@[expose] public section
namespace LM

noncomputable def R (N : Matroid Ground) (D : F) : ℤ := (N.eRk (D : Set Ground)).toNat
lemma Rfinite (N : Matroid Ground) (D : F) : N.eRk (D : Set Ground) ≠ ⊤ := by
  apply ne_top_of_le_ne_top _ (N.eRk_le_encard _)
  simp
lemma Rcard (N : Matroid Ground) (D : F) : R N D ≤ D.card := by
  unfold R
  have h := ENat.toNat_le_toNat (N.eRk_le_encard (D : Set Ground)) (by simp)
  simpa using h
lemma Rmono (N : Matroid Ground) {D E : F} (h : D ⊆ E) : R N D ≤ R N E := by
  unfold R
  exact_mod_cast ENat.toNat_le_toNat (N.eRk_mono (Finset.coe_subset.mpr h)) (Rfinite N E)
lemma Rsub (N : Matroid Ground) (D E : F) : R N (D ∪ E) + R N (D ∩ E) ≤ R N D + R N E := by
  have h := N.eRk_submod (D : Set Ground) E
  simp only [← Finset.coe_union, ← Finset.coe_inter] at h
  have hn := ENat.toNat_le_toNat h (by simp)
  rw [ENat.toNat_add (Rfinite N (D ∩ E)) (Rfinite N (D ∪ E)),
      ENat.toNat_add (Rfinite N D) (Rfinite N E)] at hn
  unfold R
  omega
lemma Rind (N : Matroid Ground) {D : F} (h : N.Indep (D : Set Ground)) : R N D = D.card := by
  simp [R, h.eRk_eq_encard]
lemma Rcirc (N : Matroid Ground) {D : F} (h : N.IsCircuit (D : Set Ground)) : R N D = (D.card : ℤ) - 1 := by
  have h1 := congrArg ENat.toNat h.eRk_add_one_eq
  rw [ENat.toNat_add (Rfinite N D) (by simp)] at h1
  simp only [ENat.toNat_one, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast] at h1
  unfold R
  omega
lemma circ_sub (N : Matroid Ground) (hN : fam N) (C D : F) (hC : C ∈ X) (hD : D ⊂ C) : R N D = D.card := by
  apply Rind
  apply (hN.2 C hC).ssubset_indep
  exact Finset.coe_ssubset.mpr hD

lemma Ruv (N : Matroid Ground) (hN : fam N) : R N U ≤ 1 := by
  have hc1 := Rcirc N (hN.2 ({0,2,3} : F) (by decide))
  have hc2 := Rcirc N (hN.2 ({1,2,3} : F) (by decide))
  have hc3 := Rcirc N (hN.2 ({0,4,5} : F) (by decide))
  have hc4 := Rcirc N (hN.2 ({1,4,5} : F) (by decide))
  have hc5 := Rcirc N (hN.2 ({2,3,4,5} : F) (by decide))
  have hi1 := circ_sub N hN ({0,2,3} : F) ({2,3} : F) (by decide) (by decide)
  have hi2 := circ_sub N hN ({0,4,5} : F) ({4,5} : F) (by decide) (by decide)
  have hA := Rsub N ({0,2,3} : F) ({1,2,3} : F)
  have hB := Rsub N ({0,4,5} : F) ({1,4,5} : F)
  change R N A + R N ({2,3} : F) ≤ _ at hA
  change R N B + R N ({4,5} : F) ≤ _ at hB
  have hAB := Rsub N A B
  rw [show A ∪ B = Finset.univ by decide, show A ∩ B = U by decide] at hAB
  have hC := Rmono N (D := ({2,3,4,5} : F)) (E := Finset.univ) (by decide)
  norm_num at hc1 hc2 hc3 hc4 hc5 hi1 hi2
  omega
lemma Rbounds (N : Matroid Ground) (hN : fam N) : R N A ≤ 2 ∧ R N B ≤ 2 ∧ R N Finset.univ ≤ 3 := by
  have hc1 := Rcirc N (hN.2 ({0,2,3} : F) (by decide))
  have hc2 := Rcirc N (hN.2 ({1,2,3} : F) (by decide))
  have hc3 := Rcirc N (hN.2 ({0,4,5} : F) (by decide))
  have hc4 := Rcirc N (hN.2 ({1,4,5} : F) (by decide))
  have hi1 := circ_sub N hN ({0,2,3} : F) ({2,3} : F) (by decide) (by decide)
  have hi2 := circ_sub N hN ({0,4,5} : F) ({4,5} : F) (by decide) (by decide)
  have hi3 := circ_sub N hN ({0,4,5} : F) ({0} : F) (by decide) (by decide)
  have hA := Rsub N ({0,2,3} : F) ({1,2,3} : F)
  have hB := Rsub N ({0,4,5} : F) ({1,4,5} : F)
  change R N A + R N ({2,3} : F) ≤ _ at hA
  change R N B + R N ({4,5} : F) ≤ _ at hB
  have hAB := Rsub N A B
  rw [show A ∪ B = Finset.univ by decide, show A ∩ B = U by decide] at hAB
  have hU := Rmono N (D := ({0} : F)) (E := U) (by decide)
  norm_num at hc1 hc2 hc3 hc4 hi1 hi2 hi3
  omega

lemma Rle_r (N : Matroid Ground) (hN : fam N) (D : F) : R N D ≤ r D := by
  have h := Rcard N D
  have hab := Rbounds N hN
  unfold r
  split
  · subst D
    simpa using h
  · split
    · rename_i hD
      rcases hD with hD | hD
      · omega
      · exact (Rmono N hD).trans (Ruv N hN)
    · split
      · rename_i hD
        rcases hD with hD | hD
        · exact (Rmono N hD).trans hab.1
        · exact (Rmono N hD).trans hab.2.1
      · have hu := (Rmono N (D := D) (E := Finset.univ) (Finset.subset_univ _)).trans hab.2.2
        exact le_min hu h
lemma r_le_card : ∀ D : F, r D ≤ D.card := by decide +kernel
lemma M_greatest : Greatest M := by
  refine ⟨M_fam, fun N hN I hI => ?_⟩
  have hf : I.Finite := Set.toFinite _
  have hEq : ((hf.toFinset : F) : Set Ground) = I := hf.coe_toFinset
  rw [← hEq] at hI ⊢
  apply (M_good _).2
  unfold good
  have h := Rle_r N hN hf.toFinset
  rw [Rind N hI] at h
  exact le_antisymm (r_le_card _) h
end LM
