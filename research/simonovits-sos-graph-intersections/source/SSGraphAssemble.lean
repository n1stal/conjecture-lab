module
public import SSGraphBase
public import SSGraphWordBound
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- Count a genuine finite partition by the fibre of its chosen anchor. -/
theorem finite_fiber_bound {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α→β) (M : ℕ)
    (h : ∀ b : β,Fintype.card {a : α // f a=b}≤M) :
    Fintype.card α≤Fintype.card β*M := by
  classical
  calc
    Fintype.card α=Fintype.card (Σ b : β,{a : α // f a=b}) :=
      Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = ∑ b : β,Fintype.card {a : α // f a=b} := Fintype.card_sigma
    _ ≤ ∑ _b : β,M := Finset.sum_le_sum fun b _=>h b
    _ = Fintype.card β*M := by simp [Nat.nsmul_eq_mul]

theorem graph_remaining_subset {n D : ℕ} {F : Finset (Graph n)} :
    F\highRows F D⊆F := Finset.sdiff_subset

theorem graph_remaining_deg {n D : ℕ} {F : Finset (Graph n)} {G : Graph n}
    (hG : G∈F\highRows F D) (v : Vtx n) : deg G v≤D := by
  classical
  by_contra hh
  exact (mem_sdiff.mp hG).2 (mem_filter.mpr ⟨(mem_sdiff.mp hG).1,v,by omega⟩)

theorem graph_split_card {n D : ℕ} (F : Finset (Graph n)) :
    (F\highRows F D).card+(highRows F D).card=F.card :=
  Finset.card_sdiff_add_card_eq_card (filter_subset _ _)

/-- The crude absolute polynomial envelope of the shared word bound,
in the actual ordered-pair edge coordinate space of size n². -/
theorem word_scale_bound (n a : ℕ) :
    n^a*(4*(n*n)+1)^2≤25*(n+1)^(a+4) := by
  have hn : n*n≤(n+1)^2 := by nlinarith
  have hq : 4*(n*n)+1≤5*(n+1)^2 := by nlinarith
  have hh : (4*(n*n)+1)^2≤25*(n+1)^4 := by
    calc
      _≤(5*(n+1)^2)^2 := Nat.pow_le_pow_left hq 2
      _=_ := by ring
  have ha : n^a≤(n+1)^a := Nat.pow_le_pow_left (by omega) a
  calc
    _≤(n+1)^a*(25*(n+1)^4) := Nat.mul_le_mul ha hh
    _=25*(n+1)^(a+4) := by rw [pow_add];ring

theorem edge_type_card (n : ℕ) : Fintype.card (Edge n)=n*n := by
  simp [Edge,Vtx]

end SSGraphIntersections
