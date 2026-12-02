module
public import FanoSource
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Module Submodule Finset Matrix
open PureMulti
set_option linter.unusedSectionVars false
def fanoPerm0:Fin 7≃Fin 7 where
  toFun:=![2,4,5,1,3,0,6]
  invFun:=![5,3,0,4,1,2,6]
  left_inv:=by decide
  right_inv:=by decide
def fanoPerm1:Fin 7≃Fin 7 where
  toFun:=![0,3,5,1,4,2,6]
  invFun:=![0,3,5,1,4,2,6]
  left_inv:=by decide
  right_inv:=by decide
def fanoPerm2:Fin 7≃Fin 7 where
  toFun:=![0,1,4,3,2,6,5]
  invFun:=![0,1,4,3,2,6,5]
  left_inv:=by decide
  right_inv:=by decide
def fanoPerm3:Fin 7≃Fin 7 where
  toFun:=![1,2,3,4,6,0,5]
  invFun:=![5,0,1,2,3,6,4]
  left_inv:=by decide
  right_inv:=by decide
def fanoPerm4:Fin 7≃Fin 7 where
  toFun:=![0,2,3,5,6,1,4]
  invFun:=![0,5,1,2,6,3,4]
  left_inv:=by decide
  right_inv:=by decide
def fanoPerm5:Fin 7≃Fin 7 where
  toFun:=![0,1,2,3,4,5,6]
  invFun:=![0,1,2,3,4,5,6]
  left_inv:=by decide
  right_inv:=by decide
def fanoPerm6:Fin 7≃Fin 7 where
  toFun:=![1,3,4,0,5,2,6]
  invFun:=![3,0,5,1,2,4,6]
  left_inv:=by decide
  right_inv:=by decide

theorem fano_line_transitive {L:Finset (Fin 7)}(hL:L∈fanoH):
    ∃ p:Fin 7≃Fin 7, (fanoH.image (fun S=>S.map p.toEmbedding)=fanoH) ∧
      ({3,4,5}:Finset (Fin 7)).map p.toEmbedding=L:=by
  simp only [fanoH,Finset.mem_insert,Finset.mem_singleton] at hL
  rcases hL with h|h|h|h|h|h|h <;> subst L
  · exact ⟨fanoPerm0,by decide,by decide⟩
  · exact ⟨fanoPerm1,by decide,by decide⟩
  · exact ⟨fanoPerm2,by decide,by decide⟩
  · exact ⟨fanoPerm3,by decide,by decide⟩
  · exact ⟨fanoPerm4,by decide,by decide⟩
  · exact ⟨fanoPerm5,by decide,by decide⟩
  · exact ⟨fanoPerm6,by decide,by decide⟩

variable {K:Type*}[hK:Field K]

theorem nonfano_q_not_multilinear_any_line (h2:(2:K)=0)(m:ℕ)(hm:0<m)
    (L:Finset (Fin 7))(hL:L∈fanoH)
    (C:Submodule K (Matrix (Fin 7) (Fin m) K))
    (hC:∀U:Submodule K (Fin 7→K),matrixCodeRank C U=m*qPavingRank 3 (fanoH.erase L) U):False:=by
  obtain ⟨p,hpImg,hpL⟩:=fano_line_transitive hL
  have hp:∀S:Finset (Fin 7),S.map p.toEmbedding∈fanoH↔S∈fanoH:=by
    intro S
    constructor
    · intro h
      rw [←hpImg] at h
      obtain ⟨T,hT,he⟩:=Finset.mem_image.mp h
      exact (Finset.map_injective p.toEmbedding he) ▸ hT
    · intro h
      rw [←hpImg]
      exact Finset.mem_image.mpr ⟨S,h,rfl⟩
  let V:=fun i=>blockSpace (codeColumns C) (p i)
  have hr:=paving_block_space_rank (fanoH.erase L) C hC
  have rankAt (S:Finset (Fin 7))(v:ℕ)(hv:pavingRank 3 nonfanoH S=v):
      finrank K ↥(S.sup V)=v*m:=by
    have he:S.sup V=familySpace (codeColumns C) (S.map p.toEmbedding):=by
      unfold familySpace
      rw [Finset.sup_map]
      rfl
    have hmemb:S.map p.toEmbedding∈fanoH.erase L ↔ S∈nonfanoH:=by
      rw [nonfanoH,Finset.mem_erase,Finset.mem_erase,hp,←hpL]
      exact and_congr_left' (not_congr ((Finset.map_injective p.toEmbedding).eq_iff))
    have hRank:pavingRank 3 (fanoH.erase L) (S.map p.toEmbedding)=pavingRank 3 nonfanoH S:=by
      unfold pavingRank
      by_cases hs:S∈nonfanoH
      · rw [ite_eq_left (hmemb.mpr hs),ite_eq_left hs]
      · rw [ite_eq_right (fun hh=>hs (hmemb.mp hh)),ite_eq_right hs,Finset.card_map]
    rw [he,hr,hRank,hv,Nat.mul_comm]
  have h:=fano_data_from_ranks m hm nonfanoH (Or.inr rfl) V rankAt
  apply nonfano_impossible_two_zero h h2
  apply disjoint_of_rank_add
  have h345:=rankAt {3,4,5} 3 (by decide)
  have h34:=rankAt {3,4} 2 (by decide)
  have h5:=rankAt {5} 1 (by decide)
  rw [show ({3,4,5}:Finset (Fin 7)).sup V=V 3⊔V 4⊔V 5 from by simp [Finset.sup_insert,Finset.sup_singleton,←sup_assoc]] at h345
  rw [show ({3,4}:Finset (Fin 7)).sup V=V 3⊔V 4 from by simp [Finset.sup_insert,Finset.sup_singleton]] at h34
  rw [show ({5}:Finset (Fin 7)).sup V=V 5 from by simp] at h5
  rw [sup_comm,h345,h34,h5]
  omega

#print axioms nonfano_q_not_multilinear_any_line
end
end CoordinateMulti
