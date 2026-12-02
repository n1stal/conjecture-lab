module
public import QHitModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
namespace QHit
open Polynomial Finset
open scoped BigOperators
variable {K V:Type*} [hK:Field K] [hFK:Fintype K] [hV:AddCommGroup V] [hM:Module K V] [hFV:Fintype V]
noncomputable instance submoduleFintype (S:Submodule K V) : Fintype S := Fintype.ofFinite _
noncomputable def tail {m:ℕ} (U:Fin (m+1)→Submodule K V) : Fin m→Submodule K V :=
  fun i=>U i.succ
def consRows {m:ℕ} (U:Fin (m+1)→Submodule K V) (v:U 0) (a:Rows (tail U)) : Rows U :=
  Fin.cases v a
def rowsHeadTailEquiv {m:ℕ} (U:Fin (m+1)→Submodule K V) :
    Rows U ≃ U 0 × Rows (tail U) where
  toFun a := ⟨a 0, fun i=>a i.succ⟩
  invFun a := consRows U a.1 a.2
  left_inv a := by funext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [consRows]
  right_inv a := by rcases a with ⟨v,t⟩; exact Prod.ext rfl (funext fun _ => rfl)

omit [Fintype K] [Fintype V] in
theorem spanRows_cons {m:ℕ} (U:Fin (m+1)→Submodule K V) (v:U 0) (a:Rows (tail U)) :
    spanRows (consRows U v a)=Submodule.span K (insert (v:V) (Set.range fun i:Fin m => (a i:V))) := by
  unfold spanRows
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Or.inl rfl
    · exact Or.inr ⟨i,rfl⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨0,rfl⟩
    · exact ⟨i.succ,rfl⟩

omit [Fintype K] [Fintype V] in
theorem rowRank_cons_zero {m:ℕ} (U:Fin (m+1)→Submodule K V) (a:Rows (tail U)) :
    rowRank (consRows U 0 a)=rowRank a := by
  unfold rowRank
  rw [spanRows_cons,Submodule.coe_zero, Submodule.span_insert_zero]
  rfl

omit [Fintype K] [Fintype V] in
theorem rowRank_empty (U:Fin 0→Submodule K V) (a:Rows U) : rowRank a=0 := by
  have h : Set.range (fun i:Fin 0=>(a i:V))=∅ := by
    ext x; simp
  unfold rowRank spanRows
  rw [h,Submodule.span_empty,finrank_bot]

noncomputable instance rowsEmptyUnique (U:Fin 0→Submodule K V) : Unique (Rows U) where
  default := fun i=>Fin.elim0 i
  uniq a := by funext i; exact Fin.elim0 i

omit [Fintype K] in
theorem sum_rows_cons {m:ℕ} (U:Fin (m+1)→Submodule K V) (f:Rows U→ℚ[X]) :
    (∑ a:Rows U,f a)=∑ v:U 0,∑ a:Rows (tail U), f (consRows U v a) := by
  classical
  calc
    _ = ∑ x:U 0 × Rows (tail U), f ((rowsHeadTailEquiv U).symm x) :=
      Fintype.sum_equiv (rowsHeadTailEquiv U) _ _ (by intro x; simp)
    _ = _ := by rw [Fintype.sum_prod_type]; rfl
end QHit
