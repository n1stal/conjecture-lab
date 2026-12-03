import EcclesCubeEdges
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith.Frontend

/-! Source-only pending guarded replay. A logarithm-free replacement for the
entropy estimate on a collection of discarded rising complements. -/
namespace UCSizeStability
open Finset EcclesDimensionFree
open scoped BigOperators
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Removing the pure subcube from a downset leaves at most one missing
immediate predecessor per row; the already proved colex edge bound suffices. -/
theorem weight_outside_le (D : Family α) (hD : IsLower D) (J : Finset α) :
    weight (D\J.powerset) ≤ (D\J.powerset).card + colexWeight (D\J.powerset).card := by
  classical
  let B := D\J.powerset
  have hrow (A : Finset α) (hA : A∈B) :
      A.card≤(A.filter (fun i=>A.erase i∈B)).card+1 := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hA
    have hnsub : ¬A⊆J := fun h=> hn (mem_powerset.mpr h)
    obtain ⟨i,hi,hiJ⟩ := Finset.not_subset.mp hnsub
    have hs : A.erase i ⊆ A.filter (fun j=>A.erase j∈B) := by
      intro j hj
      obtain ⟨hji,hjA⟩ := mem_erase.mp hj
      refine mem_filter.mpr ⟨hjA,mem_sdiff.mpr ⟨hD A ha _ (erase_subset _ _),?_⟩⟩
      intro hbad
      exact hiJ ((mem_powerset.mp hbad) (mem_erase.mpr ⟨Ne.symm hji,hi⟩))
    have hcard := card_le_card hs
    rw [card_erase_of_mem hi] at hcard
    omega
  have hs := Finset.sum_le_sum hrow
  have he := EcclesDimensionFree.Elem.colex_edges_le B
  change (∑ A∈B,A.card)≤B.card+colexWeight B.card
  simp only [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at hs
  omega

/-- Pure algebraic accounting after the exterior-first rise.  K is the true
minimal-dimensional cube size; no log or same-dyadic-bin premise appears. -/
theorem projected_loss_ledger (k m₀ h : ℕ) (E S Δ wBad : ℤ)
    (hbad : (k:ℤ)*h-2*(h:ℤ)-colexWeight h-E ≤ wBad)
    (hledger : S+Δ+wBad=E+(k+1:ℤ)*h-
      ((colexWeight (m₀+h):ℤ)-colexWeight m₀)) : S+Δ≤2*E+3*h := by
  have hn := EcclesDimensionFree.Elem.colexWeight_super m₀ h
  have hs0 : colexWeight m₀+colexWeight h≤colexWeight (m₀+h) := by omega
  have hs : (colexWeight m₀:ℤ)+colexWeight h≤colexWeight (m₀+h) := by exact_mod_cast hs0
  rw [add_mul, one_mul] at hledger
  omega

#print axioms weight_outside_le
#print axioms projected_loss_ledger
end UCSizeStability
