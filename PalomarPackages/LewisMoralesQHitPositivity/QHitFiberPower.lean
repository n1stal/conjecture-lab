module
public import QHitFiber
public import QHitRows
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
@[expose] public section
namespace QHit
open Finset Classical
open scoped BigOperators
noncomputable section
variable {K V:Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

omit [Fintype K] [Fintype V] in
theorem rowKernel_iff {m:ℕ} (U:Fin m→Submodule K V) (v:V) (a:Rows U) :
    a ∈ LinearMap.ker (rowsMap U v) ↔ ∀i, (a i:V)∈line (K:=K) v := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i
    have hi := congrArg (fun b:Rows (imageRows U v) => (b i : V ⧸ line (K:=K) v)) h
    rw [show (rowsMap U v a i : V ⧸ line (K:=K) v) = quotMap v (a i:V) from rfl] at hi
    change quotMap v (a i:V)=0 at hi
    have hm : (a i:V)∈LinearMap.ker (quotMap (K:=K) v) := LinearMap.mem_ker.mpr hi
    simpa only [quotMap,Submodule.ker_mkQ] using hm
  · intro h
    funext i
    apply Subtype.ext
    change quotMap v (a i:V)=0
    apply LinearMap.mem_ker.mp
    simpa only [quotMap,Submodule.ker_mkQ] using h i

def rowsKernelEquiv {m:ℕ} (U:Fin m→Submodule K V) (v:V) :
    LinearMap.ker (rowsMap U v) ≃ (∀ i, (U i ⊓ line (K:=K) v : Submodule K V)) where
  toFun a i := ⟨a.val i, (a.val i).property, (rowKernel_iff U v a.val).mp a.property i⟩
  invFun a := ⟨fun i=>⟨a i,(a i).property.1⟩,
    (rowKernel_iff U v _).mpr (fun i=>(a i).property.2)⟩
  left_inv a := by apply Subtype.ext; funext i; rfl
  right_inv a := by funext i; rfl

omit [Fintype K] [Fintype V] in
theorem inf_line_rank (U:Submodule K V) (v:V) (hv:v≠0) :
    Module.finrank K (U ⊓ line (K:=K) v : Submodule K V)= if v∈U then 1 else 0 := by
  classical
  unfold line
  by_cases h:v∈U
  · rw [ite_eq_left h,inf_eq_right.mpr ((Submodule.span_singleton_le_iff_mem v U).mpr h)]
    exact finrank_span_singleton hv
  · rw [ite_eq_right h, (Submodule.disjoint_span_singleton_of_notMem h).eq_bot,finrank_bot]

theorem quotFiberCount_pow {m:ℕ} (U:Fin m→Submodule K V) (v:V) (hv:v≠0) :
    quotFiberCount U v=Fintype.card K ^ (univ.filter (fun i=>v∈U i)).card := by
  classical
  calc
    _ = Nat.card (LinearMap.ker (rowsMap U v)) := by
      unfold quotFiberCount
      rw [Nat.card_eq_fintype_card]
    _ = Nat.card (∀ i, (U i ⊓ line (K:=K) v : Submodule K V)) :=
      Nat.card_congr (rowsKernelEquiv U v)
    _ = ∏ i:Fin m, Nat.card (U i ⊓ line (K:=K) v : Submodule K V) := Nat.card_pi
    _ = ∏ i:Fin m, if v∈U i then Fintype.card K else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      rw [card_submodule,inf_line_rank (U i) v hv]
      split <;> simp
    _ = _ := by
      rw [←Finset.prod_filter]
      simp

#print axioms quotFiberCount_pow
end
end QHit
