module
public import Rank
@[expose] public section
namespace LM
def g (D : F) : ℤ := if D = U then 2 else r D
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
lemma g_nonneg : ∀ D : F, 0 ≤ g D := by decide +kernel
lemma g_card : ∀ D : F, g D ≤ D.card := by decide +kernel
lemma r_le_g : ∀ D : F, r D ≤ g D := by decide +kernel
lemma g_card_U : ∀ D : F, D ⊆ U → g D = D.card := by decide +kernel
lemma r_U_sup : ∀ D : F, U ⊂ D → 2 ≤ r D := by decide +kernel
lemma r_good_witness : ∀ D : F, ∃ I : F, I ⊆ D ∧ good I ∧ r D = I.card := by decide +kernel

lemma r_eq_R (D : F) : r D = R M D := by
  have h := Rle_r M M_fam D
  obtain ⟨I,hI,hg,hr⟩ := r_good_witness D
  have hle := Rmono M hI
  rw [Rind M ((M_good I).2 hg), ← hr] at hle
  exact le_antisymm hle h
lemma r_submod (D E : F) : r (D∪E) + r (D∩E) ≤ r D + r E := by
  simp only [r_eq_R, Rsub]
lemma r_lip_union (D E : F) : r (D∪E) ≤ r E + (D \ E).card := by
  have hs := r_submod (D \ E) E
  have h1 : (D \ E) ∪ E = D ∪ E := by ext x; simp
  have h2 : (D \ E) ∩ E = ∅ := by ext x; simp
  rw [h1,h2] at hs
  have he : r ∅ = 0 := by decide
  have h3 := r_le_card (D \ E)
  omega
lemma g_mono (D E : F) (h : D ⊆ E) : g D ≤ g E := by
  by_cases hd : D = U
  · subst D
    by_cases he : E = U
    · subst E; rfl
    · have hh := r_U_sup E (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm he⟩)
      have hu : g U = 2 := by decide
      rw [hu]
      exact hh.trans (r_le_g E)
  · have h' := Rmono M h
    rw [← r_eq_R, ← r_eq_R] at h'
    rw [g,ite_eq_right hd]
    exact h'.trans (r_le_g E)
lemma g_lip (D E : F) (h : E ⊆ D) : g D ≤ g E + (D \ E).card := by
  by_cases hd : D = U
  · subst D
    rw [g_card_U U (by rfl), g_card_U E h]
    have hh := Finset.card_sdiff_add_card_eq_card h
    omega
  · rw [g,ite_eq_right hd]
    have hh := r_lip_union D E
    rw [Finset.union_eq_left.mpr h] at hh
    have hg := r_le_g E
    omega
lemma r_circ_inter (C E : F) (he : E ∈ X) (h : C ⊆ E) :
    r C = min (C.card : ℤ) (E.card - 1 : ℤ) := by
  rw [r_eq_R]
  by_cases hEq : C = E
  · subst C
    rw [Rcirc M (M_fam.2 E he)]
    exact (min_eq_right (by omega)).symm
  · have hss := Finset.ssubset_iff_subset_ne.mpr ⟨h,hEq⟩
    rw [circ_sub M M_fam E C he hss]
    have hc := Finset.card_lt_card hss
    exact (min_eq_left (by omega)).symm
lemma g_comb (C D E : F) (he : E ∈ X) (hi : C ∩ D ⊆ E) :
  g (C ∪ D) ≤ g C + g D - min ((C ∩ D).card : ℤ) (E.card - 1 : ℤ) := by
  by_cases hu : C ∪ D = U
  · have hc : C ⊆ U := hu ▸ Finset.subset_union_left
    have hd : D ⊆ U := hu ▸ Finset.subset_union_right
    rw [g_card_U C hc, g_card_U D hd, g_card_U (C∪D) hu.subset]
    have h := Finset.card_union_add_card_inter C D
    have hm := min_le_left ((C ∩ D).card : ℤ) (E.card - 1 : ℤ)
    omega
  · have hs := r_submod C D
    rw [r_circ_inter (C∩D) E he hi] at hs
    have hc := r_le_g C
    have hd := r_le_g D
    rw [g, ite_eq_right hu]
    omega
lemma r_add_circuit (C D : F) (hC : C ∈ X) (hD : ¬ C ⊆ D) :
    r (C ∪ D) ≤ r D + (C \ D).card - 1 := by
  have hs := r_submod C D
  have hss : C ∩ D ⊂ C := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.inter_subset_left,?_⟩
    intro h
    apply hD
    rw [← h]
    exact Finset.inter_subset_right
  rw [r_eq_R C, Rcirc M (M_fam.2 C hC), r_eq_R (C∩D), circ_sub M M_fam C (C∩D) hC hss] at hs
  have hh := Finset.card_sdiff_add_card_inter C D
  omega
lemma g_eq_r_union_of_circ : ∀ C D : F, C ∈ X → C ⊆ D → g D = r D := by
  intro C D hC hD
  have hx : ∀ C ∈ X, ¬ C ⊆ U := by decide
  have hne : D ≠ U := fun h => hx C hC (h ▸ hD)
  simp [g,hne]

def candidates : Finset (List F) := {[],
  [{0,2,3}], [{1,2,3}], [{0,4,5}], [{1,4,5}], [{2,3,4,5}],
  [{1,2,3},{0,2,3}], [{1,4,5},{0,4,5}], [{2,3,4,5},{0,2,3}],
  [{2,3,4,5},{1,2,3}], [{1,4,5},{0,4,5},{0,2,3}]}
instance properDec : (s : List F) → Decidable (Proper s)
  | [] => isTrue trivial
  | C::s => by
    letI := properDec s
    change Decidable (C ∈ X ∧ Proper s ∧ ¬ C ⊆ s.foldr (· ∪ ·) ∅)
    infer_instance
lemma g_witness : ∀ D : F, ∃ s ∈ candidates, Proper s ∧ g D = seqVal D s := by decide +kernel
end LM
