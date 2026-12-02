module
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Rat.Cast.Order
@[expose] public section

namespace FKM
open Finset Polynomial
noncomputable section

/-- Positive outer partition, inner partition padded with zeros.  Coordinates
    use zero-based row and column indices. -/
structure SkewShape where
  rows : ℕ
  outer : ℕ → ℕ
  inner : ℕ → ℕ
  rows_pos : 0 < rows
  outer_antitone : Antitone outer
  inner_antitone : Antitone inner
  outer_positive : ∀ i < rows, 0 < outer i
  outer_zero : ∀ i ≥ rows, outer i = 0
  inner_le : ∀ i, inner i ≤ outer i

def SkewShape.cells (S:SkewShape) : Finset (ℕ × ℕ) :=
  ((range S.rows).product (range (S.outer 0))).filter
    (fun ij=>S.inner ij.1 ≤ ij.2 ∧ ij.2 < S.outer ij.1)

def SkewShape.CountMaps (S:SkewShape) (t:ℕ) :=
  {f : ↥S.cells → Fin t // ∀ x y, x.val ≤ y.val → f x ≤ f y}

def SkewShape.orderCount (S:SkewShape) (t:ℕ) : ℕ := Nat.card (S.CountMaps t)

def SkewShape.IsOrderPolynomial (S:SkewShape) (P:ℚ[X]) : Prop :=
  ∀ t:ℕ,P.eval (t:ℚ) = (S.orderCount t:ℚ)

/-- A composition is an exponent vector of total degree n, with index
    set 0,...,L as exactly in the published conjecture. -/
def termPoly {L:ℕ} (a:Fin (L+1)→ℕ):ℚ[X] :=
  ∏ i:Fin (L+1),(X+C (i.val:ℚ))^(a i)

def HasFKM (P:ℚ[X]) (n L:ℕ):Prop :=
  ∃ terms:List (Fin (L+1)→ℕ),
    (∀ a∈terms,∑ i,a i=n) ∧ P = (terms.map termPoly).sum

def Conjecture_6_9 : Prop :=
  ∀ S:SkewShape, S.rows ≤ S.outer 0 → ∀ P:ℚ[X], S.IsOrderPolynomial P →
    HasFKM (C (S.cells.card.factorial:ℚ)*P) S.cells.card (S.outer 0)


/-- Counterexample to the *printed* shift bound in FMP Conjecture 6.9. -/
theorem conjecture_6_9_false : ¬Conjecture_6_9 := by sorry

/-- All straight d×d squares, d≥3, violate the prescribed bound L=d. -/
theorem square_counterexamples (d:ℕ) (hd:3≤d) :
    ∃ S:SkewShape, S.rows=d ∧ S.outer 0=d ∧
      ∃ P:ℚ[X], S.IsOrderPolynomial P ∧ ¬HasFKM (C (S.cells.card.factorial:ℚ)*P) S.cells.card d := by sorry

end
end FKM
