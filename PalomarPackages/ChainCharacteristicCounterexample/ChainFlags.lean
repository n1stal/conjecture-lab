module
public import ChainCoeff
@[expose] public section
namespace ChainChar
open Finset
open scoped BigOperators
variable {E : Type*} [Fintype E] [DecidableEq E]
noncomputable def rankFlats (M : Matroid E) (i : ℕ) : Finset (Finset E) := by
  classical
  exact univ.filter (fun F => cl M F = F ∧ rk M F = i)
noncomputable def intervalRank (M : Matroid E) (F G : Finset E) (i : ℕ) : Finset (Finset E) :=
  (rankFlats M i).filter (fun H => F ⊆ H ∧ H ⊆ G)
noncomputable def flatCount (M : Matroid E) (i : ℕ) : ℤ := (rankFlats M i).card
noncomputable def flagCount (M : Matroid E) (i j : ℕ) : ℤ :=
  ∑ G ∈ rankFlats M j, ((rankFlats M i).filter (· ⊆ G)).card
noncomputable def flagCount3 (M : Matroid E) (i j k : ℕ) : ℤ :=
  ∑ G ∈ rankFlats M k, ∑ H ∈ (rankFlats M j).filter (· ⊆ G), ((rankFlats M i).filter (· ⊆ H)).card

@[simp] theorem mem_rankFlats (M : Matroid E) (i:ℕ) (F : Finset E) :
    F∈rankFlats M i ↔ cl M F=F ∧ rk M F=i := by
  classical
  simp [rankFlats]

@[simp] theorem mem_intervalRank (M : Matroid E) (F G H : Finset E) (i : ℕ) :
    H∈intervalRank M F G i ↔ (cl M H=H ∧ rk M H=i) ∧ F⊆H ∧ H⊆G := by
  simp [intervalRank]

omit [DecidableEq E] in
theorem rk_mono (M : Matroid E) {F G : Finset E} (h : F⊆G) : rk M F≤rk M G := by
  unfold rk
  apply ENat.toNat_le_toNat (M.eRk_mono (by simpa using h))
  exact ne_of_lt ((M.isRkFinite_of_finite (Set.toFinite _)).eRk_lt_top)

omit [DecidableEq E] in
theorem rk_strict (M : Matroid E) (hE:M.E=Set.univ) {F G : Finset E} (hF : cl M F=F) (hle : F⊆G) (hne : F≠G) : rk M F<rk M G := by
  classical
  obtain ⟨e,heG,heF⟩ := not_subset.mp (fun h => hne (Subset.antisymm hle h))
  have he : e ∈ M.E \ M.closure (↑F:Set E) := by
    change e ∈ M.E ∧ e ∉ M.closure (↑F:Set E)
    rw [←coe_cl,hF,hE]
    simpa using heF
  have hi := M.eRk_insert_eq_add_one he
  have hm := M.eRk_mono (show insert e (↑F:Set E) ⊆ (↑G:Set E) from Set.insert_subset (by simpa using heG) (by simpa using hle))
  rw [hi] at hm
  have hng : M.eRk (↑G:Set E) ≠ ⊤ := ne_of_lt ((M.isRkFinite_of_finite (Set.toFinite _)).eRk_lt_top)
  have hnf : M.eRk (↑F:Set E) ≠ ⊤ := ne_of_lt ((M.isRkFinite_of_finite (Set.toFinite _)).eRk_lt_top)
  have := ENat.toNat_le_toNat hm hng
  rw [ENat.toNat_add hnf (by simp)] at this
  simpa [rk] using this

omit [DecidableEq E] in
theorem rk_le_rank (M : Matroid E) (hE:M.E=Set.univ) (F:Finset E) : rk M F ≤ M.eRank.toNat := by
  have hr := M.eRk_le_eRank (↑F:Set E)
  have hu : M.eRank = M.eRk (Set.univ:Set E) := by rw [Matroid.eRank_def,hE]
  rw [hu] at hr ⊢
  exact ENat.toNat_le_toNat hr (ne_of_lt ((M.isRkFinite_of_finite (Set.toFinite _)).eRk_lt_top))

omit [DecidableEq E] in
theorem top_cl (M:Matroid E) (hE:M.E=Set.univ) : cl M univ=univ := by
  apply coe_injective
  simp [hE]

omit [DecidableEq E] in
theorem top_rk (M:Matroid E) (hE:M.E=Set.univ) : rk M univ=M.eRank.toNat := by
  rw [rk, coe_univ, Matroid.eRank_def,hE]

omit [DecidableEq E] in
theorem equal_rank_flat (M : Matroid E) (hE:M.E=Set.univ) {F G:Finset E} (hF:cl M F=F) (hFG:F⊆G) (hr:rk M F=rk M G) : F=G := by
  by_contra h
  exact (ne_of_lt (rk_strict M hE hF hFG h)) hr

theorem rank_top_unique (M : Matroid E) (hE:M.E=Set.univ) : rankFlats M M.eRank.toNat = {univ} := by
  ext F
  simp only [mem_rankFlats,mem_singleton]
  constructor
  · rintro ⟨hF,hr⟩
    exact equal_rank_flat M hE hF (subset_univ _) (hr.trans (top_rk M hE).symm)
  · intro h
    subst F
    exact ⟨top_cl M hE, top_rk M hE⟩

noncomputable def W (M : Matroid E) (F G : Finset E) (i:ℕ) : ℤ :=
  ∑ H ∈ intervalRank M F G i, weight M F H

theorem weight_split (M:Matroid E) (hE:M.E=Set.univ)
    (F G : Finset E) (hG : cl M G=G) (r:ℕ) (hr:rk M G≤r) :
    (∑ i ∈ range (r+1), W M F G i) = if F=G then 1 else 0 := by
  classical
  unfold W intervalRank
  rw [←weight_cumulative M hE F G hG]
  simp_rw [sum_filter]
  have H (H:Finset E) (i:ℕ) :
      (if H∈rankFlats M i then if F⊆H∧H⊆G then weight M F H else 0 else 0)
      = if cl M H=H ∧ F⊆H ∧ H⊆G ∧ rk M H=i then weight M F H else 0 := by
    simp only [mem_rankFlats]
    split_ifs <;> tauto
  simp_rw [rankFlats, sum_filter]
  -- now a sum over ranks and all H
  rw [sum_comm]
  symm
  calc
    _ = ∑ H : Finset E, if H⊆G then weight M F H else 0 := by
      rw [←sum_filter]
      congr 1
      ext H
      simp
    _ = _ := by
      apply sum_congr rfl
      intro H _
      by_cases hH : cl M H=H ∧ F⊆H ∧ H⊆G
      · rw [sum_eq_single (rk M H)]
        · simp [hH.1,hH.2.1,hH.2.2]
        · intro i _ hi
          simp [Ne.symm hi]
        · have hmem : rk M H ∈ range (r+1) := mem_range.mpr (by have := (rk_mono M hH.2.2).trans hr; omega)
          exact fun h => False.elim (h hmem)
      · have hz : H⊆G → weight M F H=0 := by
          intro hg
          apply weight_support
          tauto
        have hsum : ∀ i, (if cl M H=H∧rk M H=i then if F⊆H∧H⊆G then weight M F H else 0 else 0)=0 := by
          intro i
          split_ifs <;> tauto
        simp only [hsum,sum_const_zero]
        by_cases hg : H⊆G <;> simp [hg, hz]


theorem W_zero (M:Matroid E) (F G:Finset E) (i:ℕ)
    (h : i < rk M F ∨ rk M G < i) : W M F G i=0 := by
  unfold W
  apply sum_eq_zero
  intro H hH
  obtain ⟨⟨_,hr⟩,hf,hg⟩ := (mem_intervalRank ..).mp hH
  have h1 := rk_mono M hf
  have h2 := rk_mono M hg
  omega

theorem W_left (M:Matroid E) (hE:M.E=Set.univ) (F G:Finset E)
    (hF:cl M F=F) (hFG:F⊆G) (i:ℕ) (hi:rk M F=i) :
    W M F G i=weight M F F := by
  have he : intervalRank M F G i={F} := by
    ext H
    simp only [mem_intervalRank,mem_singleton]
    constructor
    · rintro ⟨⟨_,hr⟩,hf,_⟩
      exact (equal_rank_flat M hE hF hf (hi.trans hr.symm)).symm
    · rintro rfl
      exact ⟨⟨hF,hi⟩,Subset.rfl,hFG⟩
  simp [W,he]

theorem W_right (M:Matroid E) (hE:M.E=Set.univ) (F G:Finset E)
    (hG:cl M G=G) (hFG:F⊆G) (i:ℕ) (hi:rk M G=i) :
    W M F G i=weight M F G := by
  have he : intervalRank M F G i={G} := by
    ext H
    simp only [mem_intervalRank,mem_singleton]
    constructor
    · rintro ⟨⟨hH,hr⟩,_,hg⟩
      exact equal_rank_flat M hE hH hg (hr.trans hi.symm)
    · rintro rfl
      exact ⟨⟨hG,hi⟩,hFG,Subset.rfl⟩
  simp [W,he]

theorem weight_diag (M:Matroid E) (hE:M.E=Set.univ) (F:Finset E) (hF:cl M F=F) :
    weight M F F=1 := by
  classical
  have h := weight_cumulative M hE F F hF
  rw [sum_eq_single F] at h
  · simpa using h
  · intro G hg hne
    apply weight_support
    intro hh
    exact hne (Subset.antisymm (mem_powerset.mp hg) hh.2.2)
  · simp

theorem weight_gap_one (M:Matroid E) (hE:M.E=Set.univ) (F G:Finset E)
    (hF:cl M F=F) (hG:cl M G=G) (hFG:F⊆G) (hr:rk M G=rk M F+1) :
    weight M F G = -1 := by
  classical
  have hne : F≠G := by intro h; subst G; omega
  have h := weight_split M hE F G hG (rk M G) (le_refl _)
  have he : ∑ i∈range (rk M G+1), W M F G i = W M F G (rk M F)+W M F G (rk M G) := by
    rw [hr, sum_range_succ, sum_range_succ]
    have hz : ∑ i∈range (rk M F), W M F G i=0 :=
      sum_eq_zero (fun i hi => W_zero M F G i (Or.inl (mem_range.mp hi)))
    rw [hz,zero_add]
  rw [he,W_left M hE F G hF hFG _ rfl,W_right M hE F G hG hFG _ rfl,weight_diag M hE F hF,ite_eq_right hne] at h
  omega

theorem weight_gap_two (M:Matroid E) (hE:M.E=Set.univ) (F G:Finset E)
    (hF:cl M F=F) (hG:cl M G=G) (hFG:F⊆G) (hr:rk M G=rk M F+2) :
    weight M F G = ((intervalRank M F G (rk M F+1)).card:ℤ)-1 := by
  classical
  have hne : F≠G := by intro h; subst G; omega
  have h := weight_split M hE F G hG (rk M G) (le_refl _)
  have he : ∑ i∈range (rk M G+1), W M F G i = W M F G (rk M F)+W M F G (rk M F+1)+W M F G (rk M G) := by
    rw [hr, sum_range_succ, sum_range_succ, sum_range_succ]
    have hz : ∑ i∈range (rk M F), W M F G i=0 :=
      sum_eq_zero (fun i hi => W_zero M F G i (Or.inl (mem_range.mp hi)))
    rw [hz,zero_add]
  have hw : W M F G (rk M F+1) = -((intervalRank M F G (rk M F+1)).card:ℤ) := by
    unfold W
    calc
      _ = ∑ H∈intervalRank M F G (rk M F+1), (-1:ℤ) := by
        apply sum_congr rfl
        intro H hh
        obtain ⟨⟨hH,hrH⟩,hFH,_⟩ := (mem_intervalRank ..).mp hh
        exact weight_gap_one M hE F H hF hH hFH hrH
      _ = _ := by simp
  rw [he,W_left M hE F G hF hFG _ rfl,W_right M hE F G hG hFG _ rfl,weight_diag M hE F hF,hw,ite_eq_right hne] at h
  omega

theorem weight_gap_three (M:Matroid E) (hE:M.E=Set.univ) (F G:Finset E)
    (hF:cl M F=F) (hG:cl M G=G) (hFG:F⊆G) (hr:rk M G=rk M F+3) :
    weight M F G = -1+((intervalRank M F G (rk M F+1)).card:ℤ)
      +((intervalRank M F G (rk M F+2)).card:ℤ)
      -∑ H∈intervalRank M F G (rk M F+2), ((intervalRank M F H (rk M F+1)).card:ℤ) := by
  classical
  have hne : F≠G := by intro h; subst G; omega
  have h := weight_split M hE F G hG (rk M G) (le_refl _)
  have he : ∑ i∈range (rk M G+1), W M F G i =
      W M F G (rk M F)+W M F G (rk M F+1)+W M F G (rk M F+2)+W M F G (rk M G) := by
    rw [hr, sum_range_succ, sum_range_succ, sum_range_succ,sum_range_succ]
    have hz : ∑ i∈range (rk M F), W M F G i=0 :=
      sum_eq_zero (fun i hi => W_zero M F G i (Or.inl (mem_range.mp hi)))
    rw [hz,zero_add]
  have hw : W M F G (rk M F+1) = -((intervalRank M F G (rk M F+1)).card:ℤ) := by
    unfold W
    calc
      _ = ∑ H∈intervalRank M F G (rk M F+1), (-1:ℤ) := by
        apply sum_congr rfl
        intro H hh
        obtain ⟨⟨hH,hrH⟩,hFH,_⟩ := (mem_intervalRank ..).mp hh
        exact weight_gap_one M hE F H hF hH hFH hrH
      _ = _ := by simp
  have hw2 : W M F G (rk M F+2) =
      (∑ H∈intervalRank M F G (rk M F+2), ((intervalRank M F H (rk M F+1)).card:ℤ))
        -((intervalRank M F G (rk M F+2)).card:ℤ) := by
    unfold W
    rw [←show (∑ H∈intervalRank M F G (rk M F+2), (1:ℤ)) = ((intervalRank M F G (rk M F+2)).card:ℤ) by simp, ←sum_sub_distrib]
    apply sum_congr rfl
    intro H hh
    obtain ⟨⟨hH,hrH⟩,hFH,_⟩ := (mem_intervalRank ..).mp hh
    exact weight_gap_two M hE F H hF hH hFH hrH
  rw [he,W_left M hE F G hF hFG _ rfl,W_right M hE F G hG hFG _ rfl,weight_diag M hE F hF,hw,hw2,ite_eq_right hne] at h
  omega

end ChainChar
