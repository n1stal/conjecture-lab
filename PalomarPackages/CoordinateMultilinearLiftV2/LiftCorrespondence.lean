module
public import LiftGeometry
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open FulcherCoordinate PureMulti FulcherCoord QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F E:Type*} [hF:Field F] [hE:Fintype E] [hD:DecidableEq E]

theorem coord_le_iff (S T:Set E):coord (F:=F) S≤coord T↔S⊆T:=by
  classical
  refine ⟨?_,fun h=>coord_mono h⟩
  intro h e he
  by_contra hnot
  have hv:Pi.single e (1:F)∈coord (F:=F) S:=by
    rw [coord,Pi.mem_spanSubset_iff]
    intro i hi
    have hne:i≠e:=fun eq=>hi (eq.symm ▸ he)
    simp [Pi.single_eq_of_ne hne]
  have ht:=h hv
  rw [coord,Pi.mem_spanSubset_iff] at ht
  simpa using ht e hnot

theorem qcyclic_flat_coord (M:Matroid E)(U:Submodule F (E→F))
    (hU:QCyclicFlat (liftRank M) U):
    ∃ S:Set E,U=coord (F:=F) S∧liftRank M U=mrank M S:=by
  obtain ⟨S,hS⟩:=liftRank_attains M U
  have hsub:U≤coord (F:=F) S:=by
    by_contra hn
    have hlt:U⊓coord (F:=F) S<U:=lt_of_le_of_ne inf_le_left (fun he=>hn (he ▸ inf_le_right))
    obtain ⟨B,hB,hBU,hD⟩:=hyperplane_between hlt
    have heq:B⊓coord (F:=F) S=U⊓coord S:=le_antisymm
      (inf_le_inf hBU.le le_rfl) (le_inf hB inf_le_right)
    have hBnd:=liftRank_le M B S
    have hR:=hU.2 B hBU hD
    have hDim:=Submodule.finrank_mono (inf_le_left:U⊓coord (F:=F) S≤U)
    have hDim2:=Submodule.finrank_lt_finrank_of_lt hlt
    unfold gap dim at *
    rw [heq] at hBnd
    omega
  rw [gap,inf_eq_left.mpr hsub,Nat.sub_self,add_zero] at hS
  have hEq:=qflat_eq_of_rank_le (liftRank_qrank M) hU.1 hsub
    (hS.trans (liftRank_coordinate (F:=F) M S).symm)
  exact ⟨S,hEq,hS⟩

theorem coord_qcyclic_flat_ordinary (M:Matroid E)(hM:M.E=Set.univ)(S:Set E)
    (h:QCyclicFlat (liftRank (F:=F) M) (coord S)):MCyclicFlat M S:=by
  classical
  constructor
  · have hsub:S⊆M.closure S:=M.subset_closure S (by rw [hM]; exact Set.subset_univ S)
    have hcl:=M.eRk_closure_eq S
    have hEq:=qflat_eq_of_rank_le (liftRank_qrank M) h.1 (coord_mono (F:=F) hsub) (by
      rw [liftRank_coordinate,liftRank_coordinate]
      unfold mrank
      rw [hcl])
    have hsub2:(M.closure S)⊆S:=(coord_le_iff (F:=F) _ _).mp hEq.ge
    exact M.isFlat_iff_closure_eq.mpr (subset_antisymm hsub2 hsub)
  · rw [mcyclic_iff_rank_delete M hM]
    intro e he
    have hs:S\{e}⊂S:=lt_of_le_of_ne Set.sdiff_subset (fun heq=>by
      have hx:e∈S\{e}:=heq.symm ▸ he
      exact hx.2 (Set.mem_singleton e))
    have hle:coord (F:=F) (S\{e})<coord S:=lt_of_le_of_ne (coord_mono hs.le) (fun hEq=>hs.ne
      (subset_antisymm hs.le ((coord_le_iff (F:=F) _ _).mp hEq.ge)))
    have hdim:dim (coord (F:=F) (S\{e}))+1=dim (coord (F:=F) S):=by
      rw [coord_dim,coord_dim,Set.ncard_sdiff_singleton_of_mem he]
      have hpos:Set.Nonempty S:=⟨e,he⟩
      have hp:=hpos.ncard_pos
      omega
    have hR:=h.2 _ hle hdim
    simpa only [liftRank_coordinate] using hR

theorem qcyclic_flat_ordinary (M:Matroid E)(hM:M.E=Set.univ)(U:Submodule F (E→F))
    (hU:QCyclicFlat (liftRank M) U):
    ∃ S:Set E,MCyclicFlat M S∧U=coord (F:=F) S∧liftRank M U=mrank M S:=by
  obtain ⟨S,hS,hR⟩:=qcyclic_flat_coord M U hU
  exact ⟨S,coord_qcyclic_flat_ordinary M hM S (hS ▸ hU),hS,hR⟩
end
end CoordinateMulti
