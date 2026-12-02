module
public import QHitModel
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
namespace QHit
open scoped BigOperators
noncomputable section
open Classical
variable {K:Type*} [hK:Field K] [hF:Fintype K] {m n:ℕ}

def boardSupport (B:Finset (Fin m×Fin n)) (i:Fin m) :
    Submodule K (Fin n→K) where
  carrier := {v | ∀ j:Fin n, (i,j)∉B → v j=0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw j hj
    change v j + w j = 0
    exact (by rw [hv j hj, hw j hj, add_zero])
  smul_mem' := by
    intro c v hv j hj
    change c * v j = 0
    rw [hv j hj, mul_zero]

def BoardMatrices (B:Finset (Fin m×Fin n)) :=
    {A:Matrix (Fin m) (Fin n) K // ∀ i j, (i,j)∉B → A i j=0}

noncomputable instance boardMatricesFintype (B:Finset (Fin m×Fin n)) :
    Fintype (BoardMatrices (K:=K) B) := by
  unfold BoardMatrices
  exact Fintype.ofFinite _

def rowsMatrixEquiv (B:Finset (Fin m×Fin n)) :
    Rows (boardSupport (K:=K) B) ≃ BoardMatrices (K:=K) B where
  toFun a := ⟨fun i j => (a i:Fin n→K) j, fun i => (a i).property⟩
  invFun A i := ⟨A.val i,A.property i⟩
  left_inv a := by funext i; exact Subtype.ext rfl
  right_inv A := Subtype.ext rfl

omit [Fintype K] in
theorem rowsMatrix_rank (B:Finset (Fin m×Fin n)) (a:Rows (boardSupport (K:=K) B)) :
    rowRank a = Matrix.rank (rowsMatrixEquiv B a).val := by
  rw [Matrix.rank_eq_finrank_span_row]
  rfl

def matrixCount (B:Finset (Fin m×Fin n)) (r:ℕ) : ℕ :=
  Nat.card {A:BoardMatrices (K:=K) B // Matrix.rank A.val=r}

theorem card_rows_rank_eq_count (B:Finset (Fin m×Fin n)) (r:ℕ) :
    (Finset.univ.filter (fun a:Rows (boardSupport (K:=K) B) => rowRank a=r)).card =
      matrixCount (K:=K) B r := by
  let e:=rowsMatrixEquiv (K:=K) B
  let e' : {a:Rows (boardSupport (K:=K) B) // rowRank a=r} ≃
      {A:BoardMatrices (K:=K) B // Matrix.rank A.val=r} :=
    { toFun := fun a=>⟨e a, (rowsMatrix_rank B a.val).symm.trans a.property⟩
      invFun := fun A=>⟨e.symm A, by rw [rowsMatrix_rank, show rowsMatrixEquiv B (e.symm A.val)=A.val from e.apply_symm_apply _]; exact A.property⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun A => Subtype.ext (e.apply_symm_apply _) }
  have h := Nat.card_congr e'
  let := Fintype.ofFinite {a:Rows (boardSupport (K:=K) B) // rowRank a=r}
  have hc : Fintype.card {a:Rows (boardSupport (K:=K) B) // rowRank a=r} =
      (Finset.univ.filter (fun a:Rows (boardSupport (K:=K) B) => rowRank a=r)).card := by
    apply Fintype.card_of_subtype
    intro a
    simp
  rw [←hc, ← Nat.card_eq_fintype_card, h]
  rfl

end
end QHit
