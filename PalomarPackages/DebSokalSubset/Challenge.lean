module
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace SubsetHankel
open Polynomial Finset

/-- The subset triangle of order p+1, in the recurrence of Deb–Sokal (1.14). -/
def S (p : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | n+1, k+1 => (k+1) * S p n (k+1) + (n+p*(k+1)).choose p * S p n k

noncomputable def row (p n : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n+1), monomial k (S p n k : ℚ)

noncomputable def minor (p : ℕ) : ℚ[X] :=
  row p 1 * row p 3 * row p 5 + row p 2 * row p 3 * row p 4 +
    row p 2 * row p 3 * row p 4 - row p 1 * row p 4 * row p 4 -
    row p 2 * row p 2 * row p 5 - row p 3 * row p 3 * row p 3

/-- Coefficientwise total positivity of the infinite Hankel matrix. -/
def CHTP (p : ℕ) : Prop :=
  ∀ (m : ℕ) (I J : Fin m → ℕ), StrictMono I → StrictMono J →
    ∀ k : ℕ, 0 ≤ (Matrix.det (Matrix.of fun i j => row p (I i + J j))).coeff k

/-- For every order p+1 at least 3, the coefficient of x^5 in the shifted
    3-by-3 Hankel minor of the row polynomials is strictly negative. -/
theorem subset_hankel_negative (p : ℕ) (hp : 2 ≤ p) :
    (minor p).coeff 5 < 0 := by sorry

/-- The unresolved negative direction of Deb–Sokal Conjecture 1.4(d). -/
theorem subset_not_CHTP (p : ℕ) (hp : 2 ≤ p) : ¬ CHTP p := by sorry

end SubsetHankel

namespace ThirdSubset

/-- Literal third-order Stirling subset recurrence, Deb–Sokal (1.14). -/
def S : ℕ → ℕ → ℕ := SubsetHankel.S 2

noncomputable def E (n j : ℕ) : ℝ := (S n (n-j) : ℝ) / S n n

noncomputable def f1 (x : ℝ) := (x-1)/(2*(3*x-1))
noncomputable def f2 (x : ℝ) := (x-2)*(5*x-7)/(40*(3*x-2)*(3*x-1))
noncomputable def f3 (x : ℝ) := (x-3)*(x-2)*(5*x^2-21*x+20)/(80*(3*x-5)*(3*x-4)*(3*x-2)*(3*x-1))

noncomputable def newtonDet (a b c : ℝ) : ℝ :=
  a*(a^3-3*a*b+3*c) - (a^2-2*b)^2

open Polynomial Finset

noncomputable def row (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n+1), monomial k (S n k : ℝ)

/-- The remaining nonreal-root case of Deb–Sokal §7.1, for every n≥4. -/
theorem subset_nonreal_complex (n : ℕ) (hn : 4 ≤ n) :
    ∃ z : ℂ, (row n |>.map Complex.ofRealHom).IsRoot z ∧ z.im ≠ 0 := by sorry

/-- The threshold is exact: rows zero through three are real-rooted. -/
theorem subset_splits_iff (n : ℕ) : (row n).Splits ↔ n ≤ 3 := by sorry

end ThirdSubset
