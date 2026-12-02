module
public import ChainFlags
@[expose] public section
namespace ChainChar
open Finset
open scoped BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]
noncomputable def pairWeight (M:Matroid E) (i j:ℕ) : ℤ :=
  ∑ G∈rankFlats M j, ∑ F∈(rankFlats M i).filter (·⊆G), weight M F G

theorem pairWeight_univ (M:Matroid E) (i j:ℕ) :
    pairWeight M i j =
    ∑ F:Finset E, ∑ G:Finset E,
    if (cl M F=F ∧ rk M F=i) ∧ (cl M G=G ∧ rk M G=j) ∧ F⊆G then weight M F G else 0 := by
  classical
  unfold pairWeight
  simp_rw [sum_filter,rankFlats,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro G _
  by_cases hG : cl M G=G ∧ rk M G=j
  · simp only [hG,true_and,ite_true]
    apply sum_congr rfl
    intro F _
    split_ifs <;> tauto
  · simp [hG]

theorem pairWeight_gap_one (M:Matroid E) (hE:M.E=Set.univ) (i j:ℕ) (h:j=i+1) :
    pairWeight M i j = -flagCount M i j := by
  unfold pairWeight flagCount
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro G hG
  calc
    _ = ∑ F∈(rankFlats M i).filter (·⊆G),(-1:ℤ) := by
      apply sum_congr rfl
      intro F hF
      obtain ⟨hF,hFG⟩ := mem_filter.mp hF
      obtain ⟨hf,hrf⟩ := (mem_rankFlats ..).mp hF
      obtain ⟨hg,hrg⟩ := (mem_rankFlats ..).mp hG
      exact weight_gap_one M hE F G hf hg hFG (by omega)
    _ = _ := by simp

theorem pairWeight_diag (M:Matroid E) (hE:M.E=Set.univ) (i:ℕ) :
    pairWeight M i i = flatCount M i := by
  unfold pairWeight flatCount
  calc
    _ = ∑ G∈rankFlats M i,(1:ℤ) := by
      apply sum_congr rfl
      intro G hG
      have he : (rankFlats M i).filter (·⊆G)={G} := by
        ext F
        simp only [mem_filter,mem_rankFlats,mem_singleton]
        constructor
        · rintro ⟨⟨hf,hrf⟩,hFG⟩
          exact equal_rank_flat M hE hf hFG (hrf.trans ((mem_rankFlats ..).mp hG).2.symm)
        · rintro rfl
          exact ⟨(mem_rankFlats ..).mp hG,Subset.rfl⟩
      rw [he,sum_singleton,weight_diag M hE G ((mem_rankFlats ..).mp hG).1]
    _ = _ := by simp

theorem pairWeight_top (M:Matroid E) (hE:M.E=Set.univ) (i j:ℕ) (hj:j=M.eRank.toNat) :
    pairWeight M i j = ∑ F∈rankFlats M i,weight M F univ := by
  unfold pairWeight
  rw [hj,rank_top_unique M hE,sum_singleton]
  congr 1
  simp

theorem interval_univ_count (M:Matroid E) (i j:ℕ) :
    (∑ F∈rankFlats M i,((intervalRank M F univ j).card:ℤ)) = flagCount M i j := by
  unfold intervalRank flagCount
  simp_rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
  rw [sum_comm]
  simp

theorem interval_univ_triple (M:Matroid E) (i j k:ℕ) :
    (∑ F∈rankFlats M i,∑ H∈intervalRank M F univ k,((intervalRank M F H j).card:ℤ))
      = flagCount3 M i j k := by
  unfold intervalRank flagCount3
  simp_rw [card_eq_sum_ones,Nat.cast_sum,Nat.cast_one,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro H _
  calc
    _ = ∑ F∈rankFlats M i,∑ G∈rankFlats M j,if F⊆G ∧ G⊆H then (1:ℤ) else 0 := by
      apply sum_congr rfl
      intro F _
      by_cases hf:F⊆H
      · simp [hf]
      · simp only [hf,false_and,ite_false]
        symm
        apply sum_eq_zero
        intro G _
        apply ite_eq_right
        exact fun h => hf (h.1.trans h.2)
    _ = ∑ G∈rankFlats M j,∑ F∈rankFlats M i,if F⊆G ∧ G⊆H then (1:ℤ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro G _
      by_cases hg:G⊆H <;> simp [hg]

theorem pairWeight_23 (M:Matroid E) (hE:M.E=Set.univ) :
    pairWeight M 2 3 = -flagCount M 2 3 := pairWeight_gap_one M hE 2 3 rfl

theorem pairWeight_34 (M:Matroid E) (hE:M.E=Set.univ) (hr:M.eRank.toNat=4) :
    pairWeight M 3 4 = -flatCount M 3 := by
  rw [pairWeight_top M hE 3 4 hr.symm]
  unfold flatCount
  calc
    _ = ∑ F∈rankFlats M 3,(-1:ℤ) := by
      apply sum_congr rfl
      intro F hF
      obtain ⟨hf,hrf⟩ := (mem_rankFlats ..).mp hF
      exact weight_gap_one M hE F univ hf (top_cl M hE) (subset_univ _) (by rw [hrf,top_rk M hE,hr])
    _ = _ := by simp

theorem pairWeight_24 (M:Matroid E) (hE:M.E=Set.univ) (hr:M.eRank.toNat=4) :
    pairWeight M 2 4 = flagCount M 2 3-flatCount M 2 := by
  rw [pairWeight_top M hE 2 4 hr.symm,←interval_univ_count]
  unfold flatCount
  calc
    _ = ∑ F∈rankFlats M 2,(((intervalRank M F univ 3).card:ℤ)-1) := by
      apply sum_congr rfl
      intro F hF
      obtain ⟨hf,hrf⟩ := (mem_rankFlats ..).mp hF
      have h := weight_gap_two M hE F univ hf (top_cl M hE) (subset_univ _) (by rw [hrf,top_rk M hE,hr])
      simpa [hrf] using h
    _ = _ := by simp [sum_sub_distrib]

theorem pairWeight_14 (M:Matroid E) (hE:M.E=Set.univ) (hr:M.eRank.toNat=4) :
    pairWeight M 1 4 = -flatCount M 1+flagCount M 1 2+flagCount M 1 3-flagCount3 M 1 2 3 := by
  rw [pairWeight_top M hE 1 4 hr.symm,←interval_univ_count,←interval_univ_count,←interval_univ_triple]
  unfold flatCount
  calc
    _ = ∑ F∈rankFlats M 1,(-1+((intervalRank M F univ 2).card:ℤ)
          +((intervalRank M F univ 3).card:ℤ)
          -∑ H∈intervalRank M F univ 3,((intervalRank M F H 2).card:ℤ)) := by
      apply sum_congr rfl
      intro F hF
      obtain ⟨hf,hrf⟩ := (mem_rankFlats ..).mp hF
      have h := weight_gap_three M hE F univ hf (top_cl M hE) (subset_univ _) (by rw [hrf,top_rk M hE,hr])
      simpa [hrf] using h
    _ = _ := by simp [sum_sub_distrib,sum_add_distrib]

theorem rank_four_splits (M:Matroid E) (hE:M.E=Set.univ) (hr:M.eRank.toNat=4) :
    chainCoeff M 3 = pairWeight M 1 4 + pairWeight M 2 3 ∧
    chainCoeff M 2 = pairWeight M 2 4 + pairWeight M 3 3 ∧
    chainCoeff M 1 = pairWeight M 3 4 := by
  classical
  constructor
  · rw [chain_coeff_weight,pairWeight_univ,pairWeight_univ,hr,←sum_add_distrib]
    apply sum_congr rfl
    intro F _
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro G _
    by_cases h:cl M F=F∧cl M G=G∧F⊆G
    · obtain ⟨hF,hG,hFG⟩ := h
      have hle := rk_mono M hFG
      have hFle := rk_le_rank M hE F
      have hGle := rk_le_rank M hE G
      rw [hr] at hFle hGle
      simp only [hF,hG,hFG,true_and,and_true]
      split_ifs <;> omega
    · simp [weight_support M F G h]
  constructor
  · rw [chain_coeff_weight,pairWeight_univ,pairWeight_univ,hr,←sum_add_distrib]
    apply sum_congr rfl
    intro F _
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro G _
    by_cases h:cl M F=F∧cl M G=G∧F⊆G
    · obtain ⟨hF,hG,hFG⟩ := h
      have hle := rk_mono M hFG
      have hFle := rk_le_rank M hE F
      have hGle := rk_le_rank M hE G
      rw [hr] at hFle hGle
      simp only [hF,hG,hFG,true_and,and_true]
      split_ifs <;> omega
    · simp [weight_support M F G h]
  · rw [chain_coeff_weight,pairWeight_univ,hr]
    apply sum_congr rfl
    intro F _
    apply sum_congr rfl
    intro G _
    by_cases h:cl M F=F∧cl M G=G∧F⊆G
    · obtain ⟨hF,hG,hFG⟩ := h
      have hle := rk_mono M hFG
      have hFle := rk_le_rank M hE F
      have hGle := rk_le_rank M hE G
      rw [hr] at hFle hGle
      simp only [hF,hG,hFG,true_and,and_true]
      split_ifs <;> omega
    · simp [weight_support M F G h]

theorem rank_four_coefficients (M:Matroid E) (hE:M.E=Set.univ) (hr:M.eRank.toNat=4) :
    chainCoeff M 3 = -(flatCount M 1-flagCount M 1 2+flagCount3 M 1 2 3-flagCount M 1 3+flagCount M 2 3) ∧
    chainCoeff M 2 = flatCount M 3+flagCount M 2 3-flatCount M 2 ∧
    chainCoeff M 1 = -flatCount M 3 := by
  have ⟨h3,h2,h1⟩ := rank_four_splits M hE hr
  rw [pairWeight_14 M hE hr,pairWeight_23 M hE] at h3
  rw [pairWeight_24 M hE hr,pairWeight_diag M hE] at h2
  rw [pairWeight_34 M hE hr] at h1
  exact ⟨by omega,by omega,h1⟩

#print axioms rank_four_coefficients
end ChainChar
