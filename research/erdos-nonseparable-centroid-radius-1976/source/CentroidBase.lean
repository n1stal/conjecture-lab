module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section

namespace Erdos1976Centroid
open Polynomial Finset
open scoped BigOperators Classical

/-- Actual monic polynomial determined by the real root occurrences. -/
def rootPoly {n : ℕ} (x : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (x i))

/-- Product of actual real distances. -/
def distProd {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ := ∏ i, |t - x i|

@[simp] theorem eval_rootPoly {n : ℕ} (x : Fin n→ℝ) (t : ℝ) :
    (rootPoly x).eval t = ∏ i, (t-x i) := by simp [rootPoly, Polynomial.eval_prod]

@[simp] theorem abs_eval_rootPoly {n : ℕ} (x : Fin n→ℝ) (t : ℝ) :
    |(rootPoly x).eval t| = distProd x t := by
  rw [eval_rootPoly, distProd, abs_prod]

@[simp] theorem rootPoly_monic {n : ℕ} (x : Fin n→ℝ) : (rootPoly x).Monic := by
  exact monic_prod_X_sub_C x Finset.univ

@[simp] theorem rootPoly_degree {n : ℕ} (x : Fin n→ℝ) : (rootPoly x).natDegree = n := by
  unfold rootPoly
  rw [Polynomial.natDegree_prod_of_monic (h := fun i _ => monic_X_sub_C (x i))]
  simp

theorem rootPoly_coeff_pred {n : ℕ} (hn : 0<n) (x : Fin n→ℝ) :
    (rootPoly x).coeff (n-1) = -∑ i, x i := by
  simpa [rootPoly] using prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin n)) x
    (by simpa using hn)

@[simp] theorem eval_rootPoly_at {n : ℕ} (x : Fin n→ℝ) (i : Fin n) :
    (rootPoly x).eval (x i)=0 := by
  rw [eval_rootPoly]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem rootPoly_root_exists {n : ℕ} (x : Fin n→ℝ) {t : ℝ}
    (ht : (rootPoly x).eval t = 0) : ∃ i, t=x i := by
  rw [eval_rootPoly, Finset.prod_eq_zero_iff] at ht
  obtain ⟨i,_,hi⟩ := ht
  exact ⟨i,sub_eq_zero.mp hi⟩

/-- A centered real root configuration with its actual entire tested interval. -/
structure Feasible (n : ℕ) (x : Fin n→ℝ) (a b : ℝ) : Prop where
  mean_zero : ∑ i, x i = 0
  ordered : a≤b
  roots : ∀ i, x i ∈ Set.Icc a b
  bound : ∀ t∈Set.Icc a b, distProd x t ≤1

def RootConfig (n : ℕ) := (Fin n→ℝ) × ℝ × ℝ

theorem Feasible.eval_bound {n : ℕ} {x : Fin n→ℝ} {a b : ℝ} (h : Feasible n x a b)
    {t : ℝ} (ht : t∈Set.Icc a b) : |(rootPoly x).eval t|≤1 := by
  rw [abs_eval_rootPoly]; exact h.bound _ ht

theorem Feasible.a_nonpos {n : ℕ} (hn : 0<n) {x : Fin n→ℝ} {a b : ℝ}
    (h : Feasible n x a b) : a≤0 := by
  have hsum : ∑ i : Fin n, a ≤ ∑ i : Fin n, x i :=
    Finset.sum_le_sum fun i _ => (h.roots i).1
  rw [h.mean_zero] at hsum
  simp [nsmul_eq_mul] at hsum
  exact nonpos_of_mul_nonpos_right hsum (by exact_mod_cast hn)

theorem Feasible.b_nonneg {n : ℕ} (hn : 0<n) {x : Fin n→ℝ} {a b : ℝ}
    (h : Feasible n x a b) : 0≤b := by
  have hsum : ∑ i : Fin n, x i ≤ ∑ i : Fin n, b :=
    Finset.sum_le_sum fun i _ => (h.roots i).2
  rw [h.mean_zero] at hsum
  simp [nsmul_eq_mul] at hsum
  exact nonneg_of_mul_nonneg_right hsum (by exact_mod_cast hn)

theorem rootPoly_eval_nonneg_right {n : ℕ} (x : Fin n→ℝ) (b : ℝ)
    (hb : ∀ i, x i≤b) : 0≤(rootPoly x).eval b := by
  rw [eval_rootPoly]; exact Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hb i)

theorem rootPoly_eval_pos_right {n : ℕ} (x : Fin n→ℝ) (b : ℝ)
    (hb : ∀ i, x i<b) : 0<(rootPoly x).eval b := by
  rw [eval_rootPoly]; exact Finset.prod_pos fun i _ => sub_pos.mpr (hb i)

theorem rootPoly_eval_left {n : ℕ} (x : Fin n→ℝ) (a : ℝ)
    (ha : ∀ i, a≤x i) : (rootPoly x).eval a=(-1:ℝ)^n*distProd x a := by
  rw [eval_rootPoly,distProd]
  calc
    (∏ i, (a - x i)) = ∏ i, ((-1:ℝ)*|a-x i|) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [abs_of_nonpos (sub_nonpos.mpr (ha i))]
      ring
    _ = (-1:ℝ)^n * ∏ i, |a-x i| := by
      rw [Finset.prod_mul_distrib]
      simp

end Erdos1976Centroid
