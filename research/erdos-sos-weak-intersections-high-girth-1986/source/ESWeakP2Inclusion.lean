module
public import ESWeakP2Base
public import Mathlib.Tactic.Push
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Classical BigOperators

/-- The probability that every site of S is selected is precisely the product
of its own Bernoulli probabilities, with no restriction on the other sites. -/
theorem probNoise_all_ones {n : ℕ} (p : Fin n→ℚ) (S : Finset (Fin n)) :
    probNoise p (fun y=>∀i∈S, y i=1) = ∏i∈S,p i := by
  classical
  let w (i : Fin n) (b : ZMod 2) : ℚ := if i∈S ∧ b≠1 then 0 else
    if b=0 then 1-p i else p i
  have hw (y : Bits n) :
      (if ∀i∈S, y i=1 then noiseMass p y else 0) = ∏i,w i (y i) := by
    by_cases h : ∀i∈S,y i=1
    · rw [if_pos h]; unfold noiseMass
      exact Finset.prod_congr rfl fun i _=> by simp [w,show ¬(i∈S ∧ y i≠1) from fun a=>a.2 (h i a.1)]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨i,hi,hb⟩:=h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [w,hi,hb]
  calc
    _ = ∑y : Bits n, ∏i,w i (y i) := Finset.sum_congr rfl fun y _=>hw y
    _ = ∏i, ∑b,w i b := (Fintype.prod_sum w).symm
    _ = ∏i, (if i∈S then p i else 1) := by
      apply Finset.prod_congr rfl
      intro i _; rw [sum_bits]
      by_cases hi : i∈S <;> simp [w,hi] <;> ring
    _ = _ := Fintype.prod_ite_mem S p

/-- Finite union bound in the literal product measure, no measure-theory API. -/
theorem probNoise_exists_finset_le {n : ℕ} {ι : Type*} (p : Fin n→ℚ)
    (hp : ∀i,0≤p i ∧ p i≤1) (T : Finset ι) (P : ι→Bits n→Prop) :
    probNoise p (fun y=>∃i∈T,P i y) ≤ ∑i∈T,probNoise p (P i) := by
  classical
  unfold probNoise
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  have hn (i : ι) : 0≤(if P i y then noiseMass p y else 0) := by
    split <;> first | exact noiseMass_nonneg hp y | exact le_rfl
  by_cases h : ∃i∈T,P i y
  · rw [if_pos h]; obtain ⟨i,hi,hiy⟩:=h
    simpa [hiy] using Finset.single_le_sum (fun j (_ : j∈T)=>hn j) hi
  · rw [if_neg h]; exact Finset.sum_nonneg fun i _=>hn i

end ErdosSos1986.P2
