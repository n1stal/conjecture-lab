module
public import NPBad
public import RecskiMinor
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.StdBasis
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false

theorem npBad_card {S:Finset (Fin 9)} (h:npBad S):S.card=3 := by
  simp only [npBad,npBadSets,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with h|h|h|h|h|h|h|h <;> subst S <;> decide

theorem npBad_inter {S T:Finset (Fin 9)} (hS:npBad S)(hT:npBad T)(hne:S≠T):
    (S∩T).card≤1 := by
  simp only [npBad,npBadSets,Finset.mem_insert,Finset.mem_singleton] at hS hT
  rcases hS with hS|hS|hS|hS|hS|hS|hS|hS <;>
    rcases hT with hT|hT|hT|hT|hT|hT|hT|hT <;>
    subst S <;> subst T <;> first | exact False.elim (hne rfl) | decide

variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

theorem replace_row (Y:Matrix (Fin 9) J K)(S:Finset (Fin 9))
    (hS:LinearIndepOn K Y.row (S:Set (Fin 9))) (hcard:0<S.card)
    (x:Fin 9)(_hx:x∉S)(hnz:Y.row x≠0):
    ∃ e∈S, LinearIndepOn K Y.row ((insert x (S.erase e)):Finset (Fin 9)) := by
  classical
  by_cases hm:Y.row x ∈ span K (Y.row '' (S:Set (Fin 9)))
  · obtain ⟨c,hc⟩:=(Submodule.mem_span_image_finset_iff_exists_fun' (R:=K)).mp hm
    have hnon:∃ e∈S,c e≠0:=by
      by_contra! h
      apply hnz
      rw [←hc]
      exact Finset.sum_eq_zero (fun e he=>by rw [h e he,zero_smul])
    obtain ⟨e,he,hce⟩:=hnon
    refine ⟨e,he,?_⟩
    have hli:LinearIndepOn K Y.row (S.erase e:Set (Fin 9)):=
      hS.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
    rw [Finset.coe_insert]
    apply hli.insert
    intro hmem
    obtain ⟨d,hd⟩:=(Submodule.mem_span_image_finset_iff_exists_fun' (R:=K)).mp hmem
    let d':Fin 9→K:=fun i=>if i=e then 0 else d i
    have heq:∑ i∈S,d' i • Y.row i=Y.row x:=by
      rw [←hd,←Finset.sum_erase_add _ _ he]
      simp only [d',ite_true,zero_smul,add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_right (Finset.mem_erase.mp hi).1]
    have h0:∑ i∈S,(c i-d' i) • Y.row i=0:=by
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib,hc,heq,sub_self]
    have H: c e-d' e=0:=linearIndepOn_iff'.mp hS S _ (fun _ h=>h) h0 e he
    simp [d',hce] at H
  · obtain ⟨e,he⟩:=Finset.card_pos.mp hcard
    refine ⟨e,he,?_⟩
    have hli:LinearIndepOn K Y.row (S.erase e:Set (Fin 9)):=
      hS.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
    rw [Finset.coe_insert]
    apply hli.insert
    exact fun h=>hm (span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))) h)

theorem chosen_rows (Y:Matrix (Fin 9) J K)(k:ℕ)(hk:k≤Y.rank):
    ∃ S:Finset (Fin 9),S.card=k∧LinearIndepOn K Y.row (S:Set (Fin 9)) := by
  obtain ⟨B,hB,hcard⟩:=RecskiRank.rank_basis (K:=K) Y.row
  have hb:B.card=Y.rank:=by
    rw [hcard,RecskiRank.vrank,Set.image_univ,←Matrix.rank_eq_finrank_span_row]
  obtain ⟨S,hSB,hS⟩:=Finset.exists_subset_card_eq (hb.symm ▸ hk)
  exact ⟨S,hS,(show LinearIndepOn K Y.row (B:Set (Fin 9)) from hB).mono (Finset.coe_subset.mpr hSB)⟩

theorem np_good_rows (Y:Matrix (Fin 9) J K)(k:ℕ)(hk:k≤Y.rank)(_hk3:k≤3)
    (hwide:∀ S:Finset (Fin 9), npBad S → k=3 → ∃ x∉S,Y.row x≠0):
    ∃ S:Finset (Fin 9),S.card=k∧¬npBad S∧(Y.submatrix (fun i:↥S=>i.val) id).rank=k := by
  classical
  obtain ⟨S,hcard,hli⟩:=chosen_rows Y k hk
  have rankOf:∀ T:Finset (Fin 9), LinearIndepOn K Y.row (T:Set (Fin 9)) →
      (Y.submatrix (fun i:↥T=>i.val) id).rank=T.card:=by
    intro T hT
    have h:LinearIndependent K (Y.submatrix (fun i:↥T=>i.val) id).row:=hT
    simpa using h.rank_matrix
  by_cases hb:npBad S
  · have hk3':k=3:=hcard.symm.trans (npBad_card hb)
    obtain ⟨x,hx,hnz⟩:=hwide S hb hk3'
    obtain ⟨e,he,hE⟩:=replace_row Y S hli (by omega) x hx hnz
    let T:=insert x (S.erase e)
    have hTcard:T.card=k:=by
      simp [T,Finset.card_insert_of_notMem (fun h=>hx (Finset.mem_of_mem_erase h)),Finset.card_erase_of_mem he,hcard,hk3']
    have hne:S≠T:=by
      intro H
      apply hx
      rw [H]
      exact Finset.mem_insert_self _ _
    have hinter:2≤(S∩T).card:=by
      calc 2=(S.erase e).card:=by simp [Finset.card_erase_of_mem he,hcard,hk3']
        _≤(S∩T).card:=Finset.card_le_card (fun i hi=>Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hi,Finset.mem_insert_of_mem hi⟩)
    have hgood:¬npBad T:=fun h=>by have :=npBad_inter hb h hne;omega
    exact ⟨T,hTcard,hgood,(rankOf T hE).trans hTcard⟩
  · exact ⟨S,hcard,hb,(rankOf S hli).trans hcard⟩

#print axioms np_good_rows
end
end PureMulti
