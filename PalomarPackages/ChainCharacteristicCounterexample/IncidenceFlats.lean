module
public import Incidence4
@[expose] public section

open Set
namespace LWW

variable {E : Type*} [Finite E] {Ls Hs : Set (Set E)} (D : Incidence4 Ls Hs)

theorem incidence_ground_mem (e:E) : e ∈ (incidenceMatroid D).E := by simp

theorem incidence_closure_small (I : Set E) (hI : I.ncard ≤ 1) :
    (incidenceMatroid D).closure I = I := by
  have hi : (incidenceMatroid D).Indep I := (incidenceMatroid_indep D I).2
    (incidence_indep_small (by omega))
  apply subset_antisymm _ ((incidenceMatroid D).subset_closure I (by simp))
  intro e he
  by_contra hn
  have hinsert : (incidenceMatroid D).Indep (insert e I) := (incidenceMatroid_indep D _).2
    (incidence_indep_small (by rw [ncard_insert_of_notMem hn]; omega))
  exact ((hi.notMem_closure_iff_of_notMem hn (incidence_ground_mem D e)).2 hinsert) he

theorem incidence_closure_line {I L : Set E} (hI : I.ncard=2) (hL : L ∈ Ls) (hIL : I ⊆ L) :
    (incidenceMatroid D).closure I = L := by
  have hi : (incidenceMatroid D).Indep I := (incidenceMatroid_indep D I).2
    (incidence_indep_small (by omega))
  ext e
  by_cases he : e ∈ I
  · exact iff_of_true ((incidenceMatroid D).subset_closure I (by simp) he) (hIL he)
  · have h := hi.notMem_closure_iff_of_notMem he (incidence_ground_mem D e)
    rw [incidenceMatroid_indep,D.insert_pair_iff hI hL hIL he] at h
    exact not_iff_not.mp h

theorem incidence_closure_plane {I H : Set E} (hI : I.ncard=3)
    (hi : incidenceIndependent Ls Hs I) (hH : H ∈ Hs) (hIH : I ⊆ H) :
    (incidenceMatroid D).closure I = H := by
  have hmi : (incidenceMatroid D).Indep I := (incidenceMatroid_indep D I).2 hi
  ext e
  by_cases he : e ∈ I
  · exact iff_of_true ((incidenceMatroid D).subset_closure I (by simp) he) (hIH he)
  · have h := hmi.notMem_closure_iff_of_notMem he (incidence_ground_mem D e)
    rw [incidenceMatroid_indep,D.insert_triple_iff hI hi hH hIH he] at h
    exact not_iff_not.mp h

theorem incidence_rank_eq_four : (incidenceMatroid D).eRank = 4 := by
  rw [Matroid.eRank_def,incidenceMatroid_ground]
  apply le_antisymm
  · rw [Matroid.eRk_le_iff]
    intro I _ hi
    have hc := ((incidenceMatroid_indep D I).1 hi).1
    rw [← (Set.toFinite I).cast_ncard_eq]
    exact_mod_cast hc
  · obtain ⟨H,hH⟩ := D.nonempty_planes
    obtain ⟨I,hIH,hI,hn⟩ := D.plane_triple H hH
    have hi := (incidence_indep_triple_iff (Hs:=Hs) hI).2 hn
    have hp : ¬ univ ⊆ H := fun hs => D.plane_proper H hH (eq_univ_of_univ_subset hs)
    obtain ⟨e,_,he⟩ := not_subset.mp hp
    have heI : e∉I := fun h => he (hIH h)
    have hInd := (D.insert_triple_iff hI hi hH hIH heI).2 he
    rw [Matroid.le_eRk_iff]
    refine ⟨insert e I,subset_univ _,(incidenceMatroid_indep D _).2 hInd,?_⟩
    rw [← (Set.toFinite _).cast_ncard_eq,ncard_insert_of_notMem heI,hI]
    norm_num

theorem incidence_rank_of_indep {I : Set E} (hi : incidenceIndependent Ls Hs I) :
    (incidenceMatroid D).eRk I = I.ncard := by
  rw [((incidenceMatroid_indep D I).2 hi).eRk_eq_encard,(Set.toFinite I).cast_ncard_eq]

theorem incidence_basis_card {I A : Set E} (h : (incidenceMatroid D).IsBasis I A)
    {r : ℕ} (hr : (incidenceMatroid D).eRk A = r) : I.ncard = r := by
  rw [← h.encard_eq_eRk, ← (Set.toFinite I).cast_ncard_eq] at hr
  exact_mod_cast hr

theorem incidence_flat_one (A : Set E) :
    (incidenceMatroid D).IsFlat A ∧ (incidenceMatroid D).eRk A = 1 ↔ ∃ a:E,A={a} := by
  constructor
  · rintro ⟨hF,hR⟩
    obtain ⟨I,hI⟩ := (incidenceMatroid D).exists_isBasis A (by simp [subset_univ])
    have hc : I.ncard=1 := incidence_basis_card D hI (by exact hR)
    have hcl := hI.closure_eq_closure
    rw [incidence_closure_small D I (by omega),hF.closure] at hcl
    rw [← hcl]
    exact ncard_eq_one.mp hc
  · rintro ⟨a,rfl⟩
    have hcl := incidence_closure_small D {a} (by simp)
    refine ⟨Matroid.isFlat_iff_closure_eq.mpr hcl,?_⟩
    rw [incidence_rank_of_indep D (incidence_indep_small (by simp))]
    simp

theorem incidence_flat_two (A : Set E) :
    (incidenceMatroid D).IsFlat A ∧ (incidenceMatroid D).eRk A = 2 ↔ A ∈ Ls := by
  constructor
  · rintro ⟨hF,hR⟩
    obtain ⟨I,hI⟩ := (incidenceMatroid D).exists_isBasis A (by simp [subset_univ])
    have hc : I.ncard=2 := incidence_basis_card D hI (by exact hR)
    obtain ⟨L,hL,hIL⟩ := D.line_of_pair hc
    have hcl := hI.closure_eq_closure
    rw [incidence_closure_line D hc hL hIL,hF.closure] at hcl
    rwa [← hcl]
  · intro hA
    obtain ⟨a,b,ha,hb,hab⟩ := pair_from_card (D.line_card A hA)
    have hc : ({a,b}:Set E).ncard=2 := ncard_pair hab
    have hsub : ({a,b}:Set E) ⊆ A := by
      intro x hx
      simp only [mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl <;> assumption
    have hcl := incidence_closure_line D hc hA hsub
    rw [← hcl]
    refine ⟨(incidenceMatroid D).isFlat_closure _,?_⟩
    rw [Matroid.eRk_closure_eq,incidence_rank_of_indep D (incidence_indep_small (by omega)),hc]
    norm_num

theorem incidence_flat_three (A : Set E) :
    (incidenceMatroid D).IsFlat A ∧ (incidenceMatroid D).eRk A = 3 ↔ A ∈ Hs := by
  constructor
  · rintro ⟨hF,hR⟩
    obtain ⟨I,hI⟩ := (incidenceMatroid D).exists_isBasis A (by simp [subset_univ])
    have hc : I.ncard=3 := incidence_basis_card D hI (by exact hR)
    have hi := (incidenceMatroid_indep D I).1 hI.indep
    obtain ⟨H,hH,_⟩ := D.plane_exists I hc ((incidence_indep_triple_iff hc).1 hi)
    have hcl := hI.closure_eq_closure
    rw [incidence_closure_plane D hc hi hH.1 hH.2,hF.closure] at hcl
    rw [← hcl]
    exact hH.1
  · intro hA
    obtain ⟨I,hIA,hI,hn⟩ := D.plane_triple A hA
    have hi : incidenceIndependent Ls Hs I := (incidence_indep_triple_iff hI).2 hn
    have hcl := incidence_closure_plane D hI hi hA hIA
    rw [← hcl]
    refine ⟨(incidenceMatroid D).isFlat_closure _,?_⟩
    rw [Matroid.eRk_closure_eq,incidence_rank_of_indep D hi,hI]
    norm_num

#print axioms incidence_rank_eq_four
#print axioms incidence_flat_one
#print axioms incidence_flat_two
#print axioms incidence_flat_three
end LWW
