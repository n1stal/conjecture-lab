module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Push

@[expose] public section
noncomputable section
namespace FYGeneric
open Finset
open scoped BigOperators Classical

abbrev V (K : Type*) (n : ℕ) := Fin n → K
abbrev I (k : ℕ) := Fin k ⊕ Fin k

def avgR {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card X
def avgC {X : Type*} [Fintype X] (f : X → ℂ) : ℂ :=
  (∑ x, f x) / Fintype.card X

theorem avgR_nonneg {X : Type*} [Fintype X] {f : X → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ avgR f := by
  exact div_nonneg (Finset.sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

theorem avgR_mono {X : Type*} [Fintype X] {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) : avgR f ≤ avgR g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem avgR_add {X : Type*} [Fintype X] (f g : X → ℝ) :
    avgR (fun x => f x + g x) = avgR f + avgR g := by
  simp [avgR, Finset.sum_add_distrib, add_div]

theorem avgR_mul_left {X : Type*} [Fintype X] (c : ℝ) (f : X → ℝ) :
    avgR (fun x => c * f x) = c * avgR f := by
  simp [avgR, ← Finset.mul_sum, mul_div_assoc]

theorem avgR_const {X : Type*} [Fintype X] [Nonempty X] (c : ℝ) :
    avgR (fun _ : X => c) = c := by
  simp [avgR, nsmul_eq_mul, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

theorem avgC_ofReal {X : Type*} [Fintype X] (f : X → ℝ) :
    avgC (fun x => (f x : ℂ)) = (avgR f : ℂ) := by
  simp [avgC, avgR]

theorem norm_avgC_le {X : Type*} [Fintype X] (f : X → ℂ) :
    ‖avgC f‖ ≤ avgR (fun x => ‖f x‖) := by
  simpa [avgC, avgR, norm_div] using
    (div_le_div_of_nonneg_right (norm_sum_le (univ : Finset X) f)
      (Nat.cast_nonneg (Fintype.card X) : 0 ≤ (Fintype.card X : ℝ)))

theorem avgC_sum {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℂ) :
    avgC (fun x => ∑ y, f x y) = ∑ y, avgC (fun x => f x y) := by
  rw [avgC, Finset.sum_comm]
  simp [avgC, div_eq_mul_inv, Finset.sum_mul]

theorem avgC_mul_right {X : Type*} [Fintype X] (f : X → ℂ) (c : ℂ) :
    avgC (fun x => f x * c) = avgC f * c := by
  simp [avgC, ← Finset.sum_mul]; ring

theorem avgC_mul_left {X : Type*} [Fintype X] (c : ℂ) (f : X → ℂ) :
    avgC (fun x => c * f x) = c * avgC f := by
  simp [avgC, ← Finset.mul_sum, mul_div_assoc]

/-- The fixed coefficient word (+1,...,+1,-1,...,-1) in the original equation. -/
def signs (K : Type*) [Ring K] (k : ℕ) : I k → K := Sum.elim (fun _ => 1) (fun _ => -1)

def lin {K J : Type*} [Field K] [Fintype J] {n : ℕ}
    (b : J → K) (x : J → V K n) : V K n := ∑ i, b i • x i

/-- Precisely one line of F_q-linear relations, including the prescribed one. -/
def Generic {K J : Type*} [Field K] [Fintype J] {n : ℕ}
    (a : J → K) (x : J → V K n) : Prop :=
  lin a x = 0 ∧ ∀ b : J → K, lin b x = 0 → ∃ t : K, ∀ i, b i = t * a i

theorem lin_signs {K : Type*} [Field K] {n k : ℕ} (x : I k → V K n) :
    lin (signs K k) x = (∑ i : Fin k, x (.inl i)) - ∑ i : Fin k, x (.inr i) := by
  simp [lin, signs, Fintype.sum_sum_type, sub_eq_add_neg, Finset.sum_neg_distrib]

end FYGeneric
