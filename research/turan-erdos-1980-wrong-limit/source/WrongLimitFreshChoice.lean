module
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Logic.Encodable.Basic

@[expose] public section
noncomputable section
namespace TuranErdos1980
open Set
open scoped Classical

/-- A fresh point in the n-th infinite allowed set, avoiding every earlier choice. -/
private def freshStep {α : Type*} (S : ℕ → Set α) (hS : ∀ n, (S n).Infinite)
    (n : ℕ) (prev : ∀ k < n, α) : α :=
  Classical.choose ((hS n).exists_notMem_finite
    (Set.finite_range (fun i : Fin n => prev i.val i.isLt)))

private theorem freshStep_spec {α : Type*} (S : ℕ → Set α) (hS : ∀ n, (S n).Infinite)
    (n : ℕ) (prev : ∀ k < n, α) :
    freshStep S hS n prev ∈ S n ∧
      freshStep S hS n prev ∉ Set.range (fun i : Fin n => prev i.val i.isLt) :=
  Classical.choose_spec ((hS n).exists_notMem_finite
    (Set.finite_range (fun i : Fin n => prev i.val i.isLt)))

private def freshSequence {α : Type*} (S : ℕ → Set α) (hS : ∀ n, (S n).Infinite)
    (n : ℕ) : α := Nat.strongRecOn n (freshStep S hS)

private theorem freshSequence_eq {α : Type*} (S : ℕ → Set α)
    (hS : ∀ n, (S n).Infinite) (n : ℕ) :
    freshSequence S hS n =
      freshStep S hS n (fun k _ => freshSequence S hS k) :=
  Nat.strongRecOn_eq (freshStep S hS) n

private theorem freshSequence_mem {α : Type*} (S : ℕ → Set α)
    (hS : ∀ n, (S n).Infinite) (n : ℕ) : freshSequence S hS n ∈ S n := by
  rw [freshSequence_eq]
  exact (freshStep_spec S hS n _).1

private theorem freshSequence_ne {α : Type*} (S : ℕ → Set α)
    (hS : ∀ n, (S n).Infinite) {k n : ℕ} (hkn : k < n) :
    freshSequence S hS k ≠ freshSequence S hS n := by
  intro he
  have h := (freshStep_spec S hS n (fun j _ => freshSequence S hS j)).2
  apply h
  refine ⟨⟨k,hkn⟩, ?_⟩
  rw [← freshSequence_eq S hS n]
  exact he

private theorem freshSequence_injective {α : Type*} (S : ℕ → Set α)
    (hS : ∀ n, (S n).Infinite) : Function.Injective (freshSequence S hS) := by
  intro k n he
  rcases lt_trichotomy k n with h | h | h
  · exact False.elim (freshSequence_ne S hS h he)
  · exact h
  · exact False.elim (freshSequence_ne S hS h he.symm)

/-- Countably many prescribed infinite allowed sets have distinct representatives,
including across different rows. No regular spacing is assumed. -/
theorem exists_injective_allowed {ι α : Type*} [Encodable ι] (i0 : ι)
    (S : ι → Set α) (hS : ∀ i, (S i).Infinite) :
    ∃ x : ι → α, Function.Injective x ∧ ∀ i, x i ∈ S i := by
  let U : ℕ → Set α := fun n => S ((Encodable.decode (α := ι) n).getD i0)
  have hU : ∀ n, (U n).Infinite := fun n => hS _
  refine ⟨fun i => freshSequence U hU (Encodable.encode i),
    (freshSequence_injective U hU).comp Encodable.encode_injective, ?_⟩
  intro i
  have hm := freshSequence_mem U hU (Encodable.encode i)
  change freshSequence U hU (Encodable.encode i) ∈
    S ((Encodable.decode (α := ι) (Encodable.encode i)).getD i0) at hm
  rw [Encodable.encodek] at hm
  exact hm

end TuranErdos1980
