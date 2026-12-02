module
public import LiftCorrespondence
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open FulcherCoordinate PureMulti FulcherCoord QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F E:Type*} [hF:Field F] [hE:Fintype E] [hD:DecidableEq E]

theorem ordinary_cyclic_flat_coord (M:Matroid E)(hM:M.E=Set.univ)(S:Set E)
    (hS:MCyclicFlat M S):QCyclicFlat (liftRank (F:=F) M) (coord S):=by
  classical
  obtain ⟨U,hU,hR⟩:=(qrank_cyclic_reconstruction (liftRank_qrank (F:=F) M) (coord S)).1
  obtain ⟨T,hT,hUT,hRank⟩:=qcyclic_flat_ordinary M hM U hU
  rw [liftRank_coordinate,hRank,hUT,←coord_inter,coord_dim,coord_dim] at hR
  have hsub:S⊆T:=by
    intro e he
    by_contra hnot
    have hEq:(S\{e})∩T=S∩T:=by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_sdiff,Set.mem_singleton_iff]
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,fun hEq=>hnot (hEq ▸ h.2)⟩,h.2⟩⟩
    have hSmall:=mrank_le_card_gap M (S\{e}) T
    rw [(mcyclic_iff_rank_delete M hM S).mp hS.2 e he,Set.ncard_sdiff_singleton_of_mem he,hEq] at hSmall
    have hlt:(S∩T).ncard<S.ncard:=Set.ncard_lt_ncard (lt_of_le_of_ne Set.inter_subset_left
      (fun heq=>hnot (show e∈T from (show e∈S∩T from heq.symm ▸ he).2)))
    omega
  rw [Set.inter_eq_left.mpr hsub,Nat.sub_self,add_zero] at hR
  have hsub2:T⊆S:=by
    intro e he
    by_contra hne
    have hn:e∉M.closure S:=by
      rw [hS.1.closure]
      exact hne
    have heG:e∈M.E:=by rw [hM];trivial
    have hinc:=M.eRk_insert_eq_add_one (show e∈M.E\M.closure S from ⟨heG,hn⟩)
    have hinc':mrank M (insert e S)=mrank M S+1:=by
      unfold mrank
      rw [hinc,ENat.toNat_add (M.isRkFinite_set S).eRk_lt_top.ne (by simp)]
      simp
    have hmono:=mrank_mono M (Set.insert_subset he hsub)
    omega
  have hEq:S=T:=subset_antisymm hsub hsub2
  rw [hUT,←hEq] at hU
  exact hU

theorem liftRank_coordinateCorresponds (M:Matroid E)(hM:M.E=Set.univ):
    CoordinateCorresponds (liftRank (F:=F) M) M:=by
  refine ⟨hM,fun S hS=>⟨ordinary_cyclic_flat_coord M hM S hS,liftRank_coordinate M S⟩,?_⟩
  exact fun U hU=>qcyclic_flat_ordinary M hM U hU

theorem liftRank_multilinear_iff [hFinite:Fintype F](M:Matroid E)(hM:M.E=Set.univ):
    QMultiRep (liftRank (F:=F) M) ↔ ClassicalMultiRep F M :=
  coordinate_multilinear_iff (liftRank M) (liftRank_qrank M) M (liftRank_coordinateCorresponds M hM)

#print axioms liftRank_coordinateCorresponds
#print axioms liftRank_multilinear_iff
end
end CoordinateMulti
