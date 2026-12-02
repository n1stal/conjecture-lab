module

public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Rify
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Lower bounds on conjugates of Pisot numbers

Source: https://arxiv.org/abs/2010.01511
Credit: @max-otc

Claim: for every Pisot number q in (1,2), every conjugate q' of q satisfies |q'| ≥ (√5-1)/2.
For every m ≥ 3 and every Pisot number q in (m, m+1), every conjugate q' satisfies
|q'| ≥ (m+1-√(m^2+2m-3))/2. The statement is the conjunction of these two conjectures.
Conventions: a Pisot number is a real algebraic integer q > 1 whose other conjugates all have modulus < 1.
Conjugates are the complex roots of the minimal polynomial of q over ℚ.
The earlier OMA statement omitted the middle interval and sharpness.
The full package proves both in Solution.lean, using the exact quartic-root constant from the paper.
-/

namespace OMA.S_arxiv_2010_01511

/-- A Pisot number: a real algebraic integer `q > 1` such that every other complex conjugate has modulus `< 1`. -/
def IsPisot (q : ℝ) : Prop :=
  1 < q ∧ IsIntegral ℤ q ∧
    ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q) = 0 → z ≠ (q : ℂ) → ‖z‖ < 1


end OMA.S_arxiv_2010_01511

open Polynomial
namespace HareSidorov

theorem conj_1_1_full :
    (∀ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q → 1<q → q<2 →
      ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 →
        (Real.sqrt 5-1)/2 ≤ ‖z‖) ∧
    (∃ c₂ : ℝ,
      (∃ r : ℂ, Polynomial.aeval r (X^4-3*X^3+X^2-2*X-1 : ℤ[X])=0 ∧ ‖r‖=c₂) ∧
      (∀ r : ℂ, Polynomial.aeval r (X^4-3*X^3+X^2-2*X-1 : ℤ[X])=0 → c₂≤‖r‖) ∧
      ∀ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q → 2<q → q<3 →
        ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 → c₂≤‖z‖) ∧
    (∀ m : ℕ, 3≤m → ∀ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q →
      (m:ℝ)<q → q<(m:ℝ)+1 → ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 →
        ((m:ℝ)+1-Real.sqrt ((m:ℝ)^2+2*m-3))/2 ≤ ‖z‖) := by
  sorry

theorem sharpness_all_intervals :
    (∃ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q ∧ 1<q ∧ q<2 ∧
      ∃ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 ∧ ‖z‖=(Real.sqrt 5-1)/2) ∧
    (∃ c₂ : ℝ,
      (∃ r : ℂ, Polynomial.aeval r (X^4-3*X^3+X^2-2*X-1 : ℤ[X])=0 ∧ ‖r‖=c₂) ∧
      (∀ r : ℂ, Polynomial.aeval r (X^4-3*X^3+X^2-2*X-1 : ℤ[X])=0 → c₂≤‖r‖) ∧
      ∃ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q ∧ 2<q ∧ q<3 ∧
        ∃ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 ∧ ‖z‖=c₂) ∧
    (∀ m : ℕ, 3≤m → ∃ q : ℝ, OMA.S_arxiv_2010_01511.IsPisot q ∧
      (m:ℝ)<q ∧ q<(m:ℝ)+1 ∧ ∃ z : ℂ, Polynomial.aeval z (minpoly ℚ q)=0 ∧
        ‖z‖=((m:ℝ)+1-Real.sqrt ((m:ℝ)^2+2*m-3))/2) := by
  sorry

end HareSidorov
