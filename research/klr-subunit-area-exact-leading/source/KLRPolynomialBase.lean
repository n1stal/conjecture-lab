module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset
open scoped BigOperators Classical

/-- An actual monic complex polynomial with the indicated root occurrences. -/
def rootPolynomial {n : ℕ} (a : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (X - C (a i))

@[simp] theorem rootPolynomial_eval {n : ℕ} (a:Fin n→ℂ) (z:ℂ) :
    (rootPolynomial a).eval z=∏ i : Fin n, (z - a i) := by
  simp [rootPolynomial,Polynomial.eval_prod]

@[simp] theorem rootPolynomial_monic {n : ℕ} (a:Fin n→ℂ) :
    (rootPolynomial a).Monic := monic_prod_X_sub_C a Finset.univ

@[simp] theorem rootPolynomial_degree {n : ℕ} (a:Fin n→ℂ) :
    (rootPolynomial a).natDegree=n := by simp [rootPolynomial]

theorem rootPolynomial_norm {n:ℕ} (a:Fin n→ℂ) (z:ℂ) :
    ‖(rootPolynomial a).eval z‖=∏ i : Fin n, ‖z-a i‖ := by
  rw [rootPolynomial_eval, norm_prod]

/-- The actual finite set of distinct inverse roots. -/
def fiberRoots (P:Polynomial ℂ) (w:ℂ) : Finset ℂ :=
  (P-C w).roots.toFinset

def RegularValue (P:Polynomial ℂ) (w:ℂ) : Prop :=
  ∀z,P.eval z=w→P.derivative.eval z≠0

end KLR2025
