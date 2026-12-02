module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

namespace SZ
open Polynomial
open scoped BigOperators

/-- The Gaussian binomial polynomial for the k by A rectangle by q-Pascal. -/
noncomputable def gaussian (k A : ℕ) : Polynomial ℤ :=
  Nat.rec (motive := fun _kMotive : ℕ => ℕ → Polynomial ℤ) (fun _aBase => 1)
    (fun _kStep g a => Nat.rec (motive := fun _aMotive : ℕ => Polynomial ℤ)
      1 (fun b p => p+X^(b+1)*g (b+1)) a) k A

def coeffZ (P : Polynomial ℤ) (r : ℤ) : ℤ := if r<0 then 0 else P.coeff r.toNat

/-- Original shift in Stanley–Zanello's notation. The parity hypothesis makes
the integer division exact, including when b exceeds m. -/
def sourceShift (k m b:ℕ) : ℤ := ((k:ℤ)*((m:ℤ)-(b:ℤ)))/2+(b:ℤ)-2*(k:ℤ)+2

/-- Nonnegative coefficients and a single monotonicity peak, including zero
padding at negative degrees and beyond the polynomial's support. -/
def NonnegativeUnimodal (P:Polynomial ℤ) : Prop :=
  (∀ r:ℤ,0≤coeffZ P r) ∧
  ∃ peak:ℤ,0≤peak ∧
    (∀ r:ℤ,r<peak → coeffZ P r≤coeffZ P (r+1)) ∧
    (∀ r:ℤ,peak≤r → coeffZ P (r+1)≤coeffZ P r)

/-- The exact polynomial in Stanley–Zanello's paper, with m,b the top
arguments of the two Gaussian polynomials and the stated integer shift. -/
noncomputable def sourcePolynomial (k m b:ℕ) : Polynomial ℤ :=
    gaussian k (m-k) - X^(sourceShift k m b).toNat * gaussian (k-2) (b-(k-2))

theorem conjecture_1_1_iv (k:ℕ) (hk:5≤k) :
    ∃ m0:ℕ, k+2≤m0 ∧ ∀ m b:ℕ,m0≤m → k-2≤b →
      ((k:ℤ)-2)*(b:ℤ)≤(k:ℤ)*(m:ℤ)-4*(k:ℤ)+4 →
      Even ((k:ℤ)*((m:ℤ)-(b:ℤ))) →
      (NonnegativeUnimodal (sourcePolynomial k m b) ↔
        ((k:ℤ)-2)*(b:ℤ)≠(k:ℤ)*(m:ℤ)-4*(k:ℤ)+2) :=
  sorry
end SZ
