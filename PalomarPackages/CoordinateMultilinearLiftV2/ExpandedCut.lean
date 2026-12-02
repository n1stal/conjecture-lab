module
public import ExplodedRank
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Matroid Finset Matrix Module Submodule
open FulcherCoordinate PureMulti
set_option linter.unusedSectionVars false
variable {E B R K J:Type*} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
variable [Fintype R] [Fintype J] [Field K]

def rowBlocks (Y:Matrix E J K):E→Matrix (J×B) B K:=
  fun e jb b=>if b=jb.2 then Y e jb.1 else 0

theorem row_block_rank (Y:Matrix E J K)(S:Finset E):
    (blockCols (rowBlocks (B:=B) Y) S).rank=
      Fintype.card B*(Y.submatrix (Subtype.val:↥S→E) id).rank := by
  rw [show blockCols (rowBlocks (B:=B) Y) S=(blockRows (B:=B) Y S).transpose from rfl,
    Matrix.rank_transpose,blockRows_rank]

theorem row_submatrix_rank (Y:Matrix E J K)(S:Finset E):
    (Y.submatrix (Subtype.val:↥S→E) id).rank=
       RecskiRank.vrank (K:=K) Y.row (S:Set E) := by
  rw [Matrix.rank_eq_finrank_span_row,RecskiRank.vrank]
  have he:Set.range ((Y.submatrix (Subtype.val:↥S→E) id).row)=Y.row '' (S:Set E):=by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [he]

theorem row_block_rep (Y:Matrix E (Fin (Fintype.card E)) K):
    BlockRepresents (Recski.vecMatroid (K:=K) Y.row) (rowBlocks (B:=B) Y) := by
  refine ⟨rfl,?_⟩
  intro S
  rw [row_block_rank,row_submatrix_rank,RecskiRank.vrank,←DeterminantalKneser.rank_eq_span
      (Recski.vecMatroid (K:=K) Y.row) Y.row (Recski.vecMatroid_rep (K:=K) Y.row)]
  rfl

theorem exploded_cut_rank (M N:Matroid E)(A:E→Matrix R B K)(C:E→Matrix J B K)
    (hA:BlockRepresents M A)(hC:BlockRepresents N C)(k:ℕ)
    (hk:∀ S:Set E,k≤nrank M S+nrank N Sᶜ)(X:Finset (E×B)):
    Fintype.card B*k≤ RecskiRank.vrank (K:=K) (explodedCols A) (X:Set (E×B))+
      RecskiRank.vrank (K:=K) (explodedCols C) (Xᶜ:Set (E×B)) := by
  have h1:=exploded_rank_levels M A hA X
  have h2:=exploded_rank_levels N C hC Xᶜ
  have hrev:∑j∈range (Fintype.card B),nrank N (level Xᶜ j)=
      ∑j∈range (Fintype.card B),nrank N ((level X j)ᶜ):=by
    rw [←Finset.sum_range_reflect (fun j=>nrank N (level Xᶜ j))]
    apply Finset.sum_congr rfl
    intro j hj
    have hj':j<Fintype.card B:=Finset.mem_range.mp hj
    have he:=level_compl_rev X (⟨j,hj'⟩:Fin (Fintype.card B))
    rw [Fin.val_rev] at he
    have hidx:Fintype.card B-1-j=Fintype.card B-(j+1):=by omega
    rw [hidx]
    exact congrArg (nrank N) he
  rw [hrev,Finset.coe_compl] at h2
  have hs:=Finset.sum_le_sum (s:=range (Fintype.card B))
    (f:=fun _=>k) (g:=fun j=>nrank M (level X j)+nrank N (level X j)ᶜ) (fun j _=>hk (level X j))
  rw [sum_add_distrib] at hs
  simp only [sum_const,card_range,nsmul_eq_mul] at hs
  exact hs.trans (Nat.add_le_add h1 h2)

#print axioms exploded_cut_rank
end
end CoordinateMulti
