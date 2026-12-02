module
public import FKMObstruction
public import FKMFidelity
@[expose] public section
namespace FKM
open Polynomial Finset

/-- Counterexample to the *printed* shift bound in FMP Conjecture 6.9. -/
theorem conjecture_6_9_false : ¬Conjecture_6_9 :=
  conjecture_6_9_false_core

/-- All straight d×d squares, d≥3, violate the prescribed bound L=d. -/
theorem square_counterexamples (d:ℕ) (hd:3≤d) :
    ∃ S:SkewShape, S.rows=d ∧ S.outer 0=d ∧
      ∃ P:ℚ[X], S.IsOrderPolynomial P ∧ ¬HasFKM (C (S.cells.card.factorial:ℚ)*P) S.cells.card d :=
  square_counterexamples_core d hd

#print axioms conjecture_6_9_false
#print axioms square_counterexamples
end FKM
