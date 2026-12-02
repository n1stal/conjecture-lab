module
public import FreeModel
public import RecskiBaseChange
@[expose] public section
namespace QFreeProduct
open Set Matrix Module
noncomputable section
universe u
variable {F K L:Type u} [Field F] [Field K] [Field L]
variable {E R C:Type*} [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R]
variable [Fintype C] [DecidableEq C]

theorem matrix_rank_field_map (g:K→+*L) (A:Matrix R C K) :
    (A.map g).rank=A.rank := by
  have h:=RecskiRank.map_rank_eq g A.col Set.univ
  unfold RecskiRank.vrank at h
  rw [Set.image_univ,Set.image_univ] at h
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols]
  exact h

/-- Extending the representation field does not change the actual rank of any
subspace over the original base field. -/
theorem representedRank_basechange {r:ℕ} (f:F→+*K) (g:K→+*L) (a:E→Fin r→K)
    (U:Submodule F (E→F)) :
    representedRank (g.comp f) (fun e j=>g (a e j)) U=representedRank f a U := by
  obtain ⟨Y,hY⟩:=FulcherCoordinate.padded_matrix U
  unfold representedRank
  rw [FulcherCoordinate.representedRank_matrix _ _ _ Y hY,
    FulcherCoordinate.representedRank_matrix _ _ _ Y hY]
  rw [←matrix_rank_field_map g ((Matrix.of fun j i=>a i j)*(Y.map f)),Matrix.map_mul]
  rfl

#print axioms representedRank_basechange
end
end QFreeProduct
