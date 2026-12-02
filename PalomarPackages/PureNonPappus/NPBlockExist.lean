module
public import NPModel
public import BlockSpecialization
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {F K:Type*}[Field F][Field K][Finite F]

theorem padded9 (U:Submodule F (Fin 9→F)):
    ∃Y:Matrix (Fin 9) (Fin 9) F,LinearMap.range Y.mulVecLin=U:=by
  have h:=FulcherCoordinate.padded_matrix U
  rw [Fintype.card_fin] at h
  exact h

theorem np_specialized_rank (f:F→+*K)(A:Fin 9→Matrix (Fin 6) (Fin 2) K)
    (hA:∀S:Finset (Fin 9),(blockCols A S).rank=2*npRank S)
    (Y:Submodule F (Fin 9→F)→Matrix (Fin 9) (Fin 9) F)
    (hY:∀U,LinearMap.range (Y U).mulVecLin=U):
    ∃ T:IntermediateField K (AlgebraicClosure K), FiniteDimensional K T ∧
      ∃t:Fin 9→T,∀U:Submodule F (Fin 9→F),
      (blockMatrix (fun e=>(A e).map (algebraMap K T))
        ((Y U).map ((algebraMap K T).comp f)) t).rank=2*npQRank U:=by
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
    rw [hA,npRank,ite_eq_right (hsGood U),Nat.min_eq_left (hsCard U ▸ (npQRank_le U).2)]
    simp [Nat.mul_comm]
  have hy:∀U:I,((YK U).submatrix (fun i:↥(S U)=>i.val) id).rank=(S U).card:=by
    intro U
    change (((Y U).submatrix (fun i:↥(S U)=>i.val) id).map f).rank=_
    rw [generic_rank_map,hsRank,hsCard]
  obtain ⟨T,hT,t,ht⟩:=block_specialization_family A YK S ha hy
  refine ⟨T,hT,t,?_⟩
  intro U
  let A' := fun e=>(A e).map (algebraMap K T)
  let Y' := (YK U).map (algebraMap K T)
  let Bm := blockMatrix A' Y' t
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
      have hc:=block_rank_cut_map (algebraMap K T) A (YK U) t H
      change Bm.rank≤_ at hc
      rw [hA,npRank,ite_eq_left hH,hzero,Matrix.rank_zero,mul_zero,add_zero] at hc
      rw [npQRank,ite_eq_left ⟨H,hH,hU⟩]
      exact hc
    · have h0:(blockCols A ∅).rank=0:=by rw [hA];decide
      have hc:=block_rank_cut_map (algebraMap K T) A (YK U) t ∅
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

#print axioms np_specialized_rank
end
end PureMulti
