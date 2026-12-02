module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace LWWReal
open Finset Submodule Module
open scoped BigOperators
noncomputable section
open Classical
set_option linter.unusedSectionVars false

variable {E V:Type*} [Fintype E] [DecidableEq E]
variable [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

def sign3 (x:ℝ):Fin 3 := if x<0 then 0 else if x=0 then 1 else 2

theorem sign3_zero_iff (x:ℝ) : sign3 x=1 ↔ x=0 := by
  unfold sign3
  by_cases h : x<0 <;> by_cases hz : x=0 <;> simp [h,hz]

theorem sign3_neg_iff (x:ℝ) : sign3 x=0 ↔ x<0 := by
  unfold sign3
  by_cases h : x<0 <;> by_cases hz : x=0 <;> simp [h,hz]

theorem sign3_pos_iff (x:ℝ) : sign3 x=2 ↔ 0<x := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [sign3,h,not_lt_of_ge h.le]
  · simp [h,sign3]
  · simp [sign3,not_lt_of_ge h.le,ne_of_gt h,h]

def zeros (A:Finset E)(f:E→Fin 3):Finset E := A.filter (fun e=>f e=1)

def zeroSpace (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E):Submodule ℝ V :=
  S ⊓ ⨅ e : {e // e∈A}, LinearMap.ker (L e.val)

theorem mem_zeroSpace (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(x:V) :
    x∈zeroSpace L S A ↔ x∈S ∧ ∀e∈A,L e x=0 := by
  simp [zeroSpace,mem_iInf,LinearMap.mem_ker]

theorem zeroSpace_empty (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V) : zeroSpace L S ∅=S := by
  ext x; simp [mem_zeroSpace]

theorem zeroSpace_insert (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(e:E) :
    zeroSpace L S (insert e A)=zeroSpace L S A ⊓ LinearMap.ker (L e) := by
  ext x; simp only [mem_zeroSpace,mem_insert,Submodule.mem_inf,LinearMap.mem_ker]
  constructor
  · rintro ⟨hs,h⟩; exact ⟨⟨hs,fun a ha=>h a (Or.inr ha)⟩,h e (Or.inl rfl)⟩
  · rintro ⟨⟨hs,h⟩,he⟩
    exact ⟨hs,fun a ha=>ha.elim (fun hEq=>hEq.symm ▸ he) (h a)⟩

def realized (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(f:E→Fin 3):Prop :=
  (∀e∉A,f e=1) ∧ ∃x∈S,∀e∈A,sign3 (L e x)=f e

def faces (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E):Finset (E→Fin 3) :=
  univ.filter (realized L S A)

def weight (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(B:Finset E):ℤ :=
  (-1:ℤ)^(finrank ℝ (zeroSpace L S B))

theorem realized_zero (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(A:Finset E)(f:E→Fin 3)(x:V)
    (hx:x∈S)(hf:∀e∈A,sign3 (L e x)=f e): x∈zeroSpace L S (zeros A f) := by
  rw [mem_zeroSpace]
  refine ⟨hx,?_⟩
  intro e he
  rw [zeros,mem_filter] at he
  exact (sign3_zero_iff _).mp ((hf e he.1).trans he.2)

theorem weight_sq (L:E→V→ₗ[ℝ]ℝ)(S:Submodule ℝ V)(B:Finset E) :
    weight L S B * weight L S B=1 := by
  unfold weight
  rw [←pow_add,←two_mul,pow_mul]; norm_num

end
end LWWReal
