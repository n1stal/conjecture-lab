module
public import NPGenericFinite
public import NPGrid
public import NPCodeExist
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u v
variable {F:Type u} {K:Type v}[Field F][Field K][Fintype F][Fintype K]

theorem np_subspace_card_bound :
    letI : Fintype (Submodule F (Fin 9→F)):=Fintype.ofFinite _
    Fintype.card (Submodule F (Fin 9→F))≤(Fintype.card F)^81 := by
  classical
  letI : Fintype (Submodule F (Fin 9→F)):=Fintype.ofFinite _
  choose Y hY using fun U:Submodule F (Fin 9→F)=>padded9 U
  have hYi : Function.Injective Y:=by
    intro U V h
    rw [←hY U,←hY V,h]
  have hc:=Fintype.card_le_of_injective Y hYi
  change Fintype.card (Submodule F (Fin 9→F))≤Fintype.card (Fin 9→Fin 9→F) at hc
  simpa [Fintype.card_fun,←pow_mul] using hc

theorem np_specialized_same_field (f:F→+*K)(A:Fin 9→Matrix (Fin 6) (Fin 2) K)
    (hA:∀S:Finset (Fin 9),(blockRestriction A S).rank=2*npRank S)
    (hcard:6*(Fintype.card F)^81<Fintype.card K)
    (Y:Submodule F (Fin 9→F)→Matrix (Fin 9) (Fin 9) F)
    (hY:∀U,LinearMap.range (Y U).mulVecLin=U):
    ∃t:Fin 9→K,∀U:Submodule F (Fin 9→F), (blockMatrix A ((Y U).map f) t).rank=2*npQRank U:=by
  classical
  let I:=Submodule F (Fin 9→F)
  let :Fintype I:=Fintype.ofFinite I
  have hPivot:∀ U:I,∃S:Finset (Fin 9),S.card=npQRank U∧¬npBad S∧
      ((Y U).submatrix (fun i:↥S=>i.val) id).rank=npQRank U:=
    fun U=>np_pivots (Y U) U (hY U)
  choose S hsCard hsGood hsRank using hPivot
  let YK:I→Matrix (Fin 9) (Fin 9) K:=fun U=>(Y U).map f
  have ha:∀U:I,(blockCols A (S U)).rank=(S U).card*Fintype.card (Fin 2):=by
    intro U
    change (blockRestriction A (S U)).rank=_
    rw [hA,npRank,ite_eq_right (hsGood U),Nat.min_eq_left (hsCard U ▸ (npQRank_le U).2)]
    simp [Nat.mul_comm]
  have hy:∀U:I,((YK U).submatrix (fun i:↥(S U)=>i.val) id).rank=(S U).card:=by
    intro U
    change (((Y U).submatrix (fun i:↥(S U)=>i.val) id).map f).rank=_
    rw [generic_rank_map,hsRank,hsCard]
  have hsize:∑U:I,(S U).card*Fintype.card (Fin 2)<Fintype.card K:=by
    calc
      _≤∑_U:I,6:=Finset.sum_le_sum (fun U _=>by rw [Fintype.card_fin,hsCard];have :=(npQRank_le U).2;omega)
      _=Fintype.card I*6:=by simp
      _≤6*(Fintype.card F)^81:=by have h:=np_subspace_card_bound (F:=F);change Fintype.card I≤_ at h;omega
      _<_:=hcard
  obtain ⟨t,ht⟩:=block_specialization_same_field A YK S ha hy hsize
  refine ⟨t,?_⟩
  intro U
  let Bm:=blockMatrix A (YK U) t
  change Bm.rank=2*npQRank U
  apply le_antisymm
  · have h6:Bm.rank≤6:=by simpa using Bm.rank_le_card_height
    by_cases hb:badSpace U
    · obtain ⟨H,hH,hU⟩:=hb
      have hz:∀ i∉H,(Y U).row i=0:=bad_rows_zero (Y U) U (hY U) H hU.le
      have hzero:(YK U).submatrix (fun i:↥Hᶜ=>i.val) id =0:=by
        ext i j
        change f (Y U i.val j)=0
        have hi:i.val∉H:=Finset.mem_compl.mp i.property
        rw [show Y U i.val j=0 from congrFun (hz i.val hi) j,map_zero]
      have hc:=block_rank_cut A (YK U) t H
      change Bm.rank≤(blockRestriction A H).rank+_ at hc
      rw [hA,npRank,ite_eq_left hH,hzero,Matrix.rank_zero,mul_zero,add_zero] at hc
      rw [npQRank,ite_eq_left ⟨H,hH,hU⟩]
      exact hc
    · have h0:(blockCols A ∅).rank=0:=by
        change (blockRestriction A ∅).rank=0
        rw [hA];decide
      have hc:=block_rank_cut A (YK U) t ∅
      change Bm.rank≤_ at hc
      rw [h0,zero_add,Fintype.card_fin] at hc
      have hp:=Matrix.rank_submatrix_le (YK U) (Subtype.val:↥(∅:Finset (Fin 9))ᶜ→Fin 9) id
      have hYK:(YK U).rank=finrank F U:=by
        change ((Y U).map f).rank=_
        rw [generic_rank_map]
        change finrank F (Y U).mulVecLin.range=_
        rw [hY]
      rw [hYK] at hp
      rw [npQRank,ite_eq_right hb]
      omega
  · have h:=ht U
    change (S U).card*Fintype.card (Fin 2)≤Bm.rank at h
    rw [hsCard,Fintype.card_fin,Nat.mul_comm] at h
    exact h

#print axioms np_specialized_same_field
end
end PureMulti
