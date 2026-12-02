module
public import BlockRowsRank
@[expose] public section
namespace PureMulti
open Matrix Module Submodule Set Finset Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {K E J B R:Type*} [hK:Field K] [hE:Fintype E] [hJ:Fintype J] [hB:Fintype B] [hR:Fintype R]
variable [hDE:DecidableEq E] [hDB:DecidableEq B]

def blockCols (A:E→Matrix R B K)(S:Finset E):Matrix R (↥S×B) K:=fun i eb=>A eb.1 i eb.2

def blockMatrix {L:Type*}[CommSemiring L](A:E→Matrix R B L)(Y:Matrix E J L)(t:E→L):Matrix R (J×B) L:=
  fun i jb=>∑e:E,A e i jb.2*t e*Y e jb.1

def blockPartial (A:E→Matrix R B K)(Y:Matrix E J K)(t:E→K)(S:Finset E):Matrix R (J×B) K:=
  fun i jb=>∑e∈S,A e i jb.2*t e*Y e jb.1

theorem blockPartial_factor_right (A:E→Matrix R B K)(Y:Matrix E J K)(t:E→K)(S:Finset E):
    blockPartial A Y t S=blockCols A S*blockRows (fun e j=>t e*Y e j) S := by
  ext i jb
  simp only [blockPartial,Matrix.mul_apply,blockCols,blockRows,Fintype.sum_prod_type]
  rw [Finset.sum_subtype S (fun _=>Iff.rfl) (fun e=>A e i jb.2*t e*Y e jb.1)]
  apply Finset.sum_congr rfl
  intro e _
  rw [show (∑ b:B,A e i b*(if b=jb.2 then t e*Y e jb.1 else 0)) = A e i jb.2*(t e*Y e jb.1) by simp [mul_ite]]
  ring

theorem blockPartial_factor_left (A:E→Matrix R B K)(Y:Matrix E J K)(t:E→K)(S:Finset E):
    blockPartial A Y t S=blockCols (fun e i b=>A e i b*t e) S*blockRows Y S := by
  ext i jb
  simp only [blockPartial,Matrix.mul_apply,blockCols,blockRows,Fintype.sum_prod_type]
  rw [Finset.sum_subtype S (fun _=>Iff.rfl) (fun e=>A e i jb.2*t e*Y e jb.1)]
  apply Finset.sum_congr rfl
  intro e _
  simp [mul_ite]

theorem blockPartial_rank_cols (A:E→Matrix R B K)(Y:Matrix E J K)(t:E→K)(S:Finset E):
    (blockPartial A Y t S).rank≤(blockCols A S).rank := by
  rw [blockPartial_factor_right]
  exact Matrix.rank_mul_le_left _ _

theorem blockPartial_rank_rows (A:E→Matrix R B K)(Y:Matrix E J K)(t:E→K)(S:Finset E):
    (blockPartial A Y t S).rank≤Fintype.card B*(Y.submatrix (Subtype.val:↥S→E) id).rank := by
  rw [blockPartial_factor_left,←blockRows_rank (B:=B)]
  exact Matrix.rank_mul_le_right _ _

theorem blockMatrix_indicator (A:E→Matrix R B K)(Y:Matrix E J K)(S:Finset E):
    blockMatrix A Y (fun e=>if e∈S then 1 else 0)=blockCols A S*blockRows Y S := by
  have h:(blockMatrix A Y (fun e=>if e∈S then 1 else 0))=blockPartial A Y (fun _=>1) S:=by
    ext i jb
    unfold blockMatrix blockPartial
    calc
      _ = ∑e:E,if e∈S then A e i jb.2*Y e jb.1 else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he:e∈S <;> simp [he]
      _ = _ := by rw [←Finset.sum_filter (·∈S)];simp
  rw [h,blockPartial_factor_left]
  simp

theorem block_rank_lower_indicator (A:E→Matrix R B K)(Y:Matrix E J K)(S:Finset E)
    (hA:(blockCols A S).rank=S.card*Fintype.card B)
    (hY:(Y.submatrix (Subtype.val:↥S→E) id).rank=S.card):
    S.card*Fintype.card B≤(blockMatrix A Y (fun e=>if e∈S then 1 else 0)).rank := by
  rw [blockMatrix_indicator]
  have h:=Matrix.rank_mul_ge (blockCols A S) (blockRows (B:=B) Y S)
  rw [hA,blockRows_rank,hY,Fintype.card_prod,Fintype.card_coe] at h
  rw [Nat.mul_comm (Fintype.card B) S.card] at h
  omega

theorem rank_add_le (A C:Matrix R J K): (A+C).rank≤A.rank+C.rank := by
  simp only [Matrix.rank_eq_finrank_span_cols]
  let U:=Submodule.span K (Set.range A.col)
  let V:=Submodule.span K (Set.range C.col)
  have hle:Submodule.span K (Set.range (A+C).col)≤U⊔V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hA:A.col j∈U:=Submodule.subset_span (Set.mem_range_self j)
    have hC:C.col j∈V:=Submodule.subset_span (Set.mem_range_self j)
    exact Submodule.add_mem _ ((show U≤U⊔V from le_sup_left) hA) ((show V≤U⊔V from le_sup_right) hC)
  have h1:=Submodule.finrank_mono hle
  have h2:=Submodule.finrank_sup_add_finrank_inf_eq U V
  change _≤Module.finrank K U+Module.finrank K V
  omega

theorem block_rank_cut (A:E→Matrix R B K)(Y:Matrix E J K)(t:E→K)(S:Finset E):
    (blockMatrix A Y t).rank≤(blockCols A S).rank+Fintype.card B*(Y.submatrix (Subtype.val:↥Sᶜ→E) id).rank := by
  have he:blockMatrix A Y t=blockPartial A Y t S+blockPartial A Y t Sᶜ:=by
    ext i jb
    simp only [blockMatrix,blockPartial,Matrix.add_apply]
    exact (Finset.sum_add_sum_compl S _).symm
  rw [he]
  exact (rank_add_le _ _).trans (Nat.add_le_add (blockPartial_rank_cols A Y t S) (blockPartial_rank_rows A Y t Sᶜ))
#print axioms block_rank_lower_indicator
#print axioms block_rank_cut
end
end PureMulti
