module
public import ExpandedSpecialize
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open FulcherCoordinate PureMulti FulcherCoord QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F K L E:Type*} [Field F] [Field K] [Field L] [Fintype E] [DecidableEq E]
variable {m r:ℕ}

def scaledBlocks (g:K→+*L)(A:E→Matrix (Fin r) (Fin m) K)(t:E×Fin m→L):
    E→Matrix (Fin r) (Fin m) L := fun e i b =>g (A e i b)*t (e,b)

theorem scaled_block_cols_rank_le (g:K→+*L)(A:E→Matrix (Fin r) (Fin m) K)(t:E×Fin m→L)(S:Finset E):
    (blockCols (scaledBlocks g A t) S).rank≤(blockCols A S).rank:=by
  have he:blockCols (scaledBlocks g A t) S =
      (blockCols A S).map g * Matrix.diagonal (fun p:↥S×Fin m=>t (p.1.val,p.2)):=by
    ext i p
    rw [Matrix.mul_diagonal]
    rfl
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (generic_rank_map g _).le

theorem diagonal_block_eq (g:K→+*L)(A:E→Matrix (Fin r) (Fin m) K)
    (Y:Matrix E (Fin (Fintype.card E)) K)(t:E×Fin m→L):
    diagonalMatrix (fun p i=>g (explodedCols A p i)) (fun p j=>g (flatRows Y p j)) t =
      (blockMatrix (scaledBlocks g A t) (Y.map g) (fun _=>1)).submatrix id (Fintype.equivFin _).symm:=by
  classical
  ext i j
  let ef:=Fintype.equivFin (Fin (Fintype.card E)×Fin m)
  let jb:=ef.symm j
  change ∑p:E×Fin m,g (A p.1 i p.2)*t p*g (if p.2=jb.2 then Y p.1 jb.1 else 0)=
      ∑e:E,g (A e i jb.2)*t (e,jb.2)*1*g (Y e jb.1)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = ∑ b:Fin m,if b=jb.2 then g (A e i b)*t (e,b)*g (Y e jb.1) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb:b=jb.2 <;> simp [hb]
    _ = _ := by simp

theorem diagonal_block_rank (g:K→+*L)(A:E→Matrix (Fin r) (Fin m) K)
    (Y:Matrix E (Fin (Fintype.card E)) K)(t:E×Fin m→L):
    (diagonalMatrix (fun p i=>g (explodedCols A p i)) (fun p j=>g (flatRows Y p j)) t).rank =
      (blockMatrix (scaledBlocks g A t) (Y.map g) (fun _=>1)).rank:=by
  rw [diagonal_block_eq]
  exact Matrix.rank_submatrix _ (Equiv.refl _) (Fintype.equivFin _).symm

theorem rank_bound_from_blocks
    (rQ:Submodule F (E→F)→ℕ)(hr:QRank rQ)(M:Matroid E)(hc:CoordinateCorresponds rQ M)
    (f:F→+*K)(g:K→+*L)(A:E→Matrix (Fin r) (Fin m) K)(hA:BlockRepresents M A)
    (t:E×Fin m→L)(U:Submodule F (E→F))(Y:Matrix E (Fin (Fintype.card E)) F)
    (hY:LinearMap.range Y.mulVecLin=U):
    (blockMatrix (scaledBlocks g A t) (Y.map (g.comp f)) (fun _=>1)).rank≤m*rQ U :=by
  classical
  obtain ⟨S,hS⟩:=(coordinate_reconstruction rQ hr M hc U).1
  have hcut:=block_rank_cut (scaledBlocks g A t) (Y.map (g.comp f)) (fun _=>1) S.toFinset
  have ha:=scaled_block_cols_rank_le g A t S.toFinset
  rw [hA.2,Fintype.card_fin,Set.coe_toFinset] at ha
  have hy:((Y.map (g.comp f)).submatrix (Subtype.val:↥S.toFinsetᶜ→E) id).rank=
      finrank F U-finrank F ↥(U⊓coord S) :=by
    rw [row_submatrix_rank,Finset.coe_compl,Set.coe_toFinset]
    change RecskiRank.vrank (K:=L) (fun e j=>(g.comp f) (Y e j)) Sᶜ=_
    rw [RecskiRank.map_rank_eq (g.comp f) Y,row_projection_rank Y U hY S]
    rfl
  rw [Fintype.card_fin,hy] at hcut
  have hh:=hcut.trans (Nat.add_le_add_right ha _)
  change rQ U=nrank M S+(finrank F U-finrank F ↥(U⊓coord S)) at hS
  rw [←Nat.mul_add,←hS] at hh
  exact hh

#print axioms rank_bound_from_blocks
end
end CoordinateMulti
