module
public import FMPConnected
public import FMPQzero
public import FMPRawShape

@[expose] public section
namespace FMPShifted
open Polynomial
noncomputable section

/-- The linear coefficient is nonnegative for every nonempty connected
shifted skew diagram. The three cases cover every number of free diagonal rows. -/
theorem connected_linear (S:Shape)(hc:S.Connected)(hn:0<S.n)
    (P:ℚ[X])(hP:S.IsOrderPolynomial P):0≤P.coeff 1 := by
  by_cases hq:S.n-S.r=0
  · exact qzero_linear S hn hc hq hP
  by_cases hq':S.n-S.r=1
  · exact qone_linear S hc hq' hP
  exact connected_linear_ge_two S hc (by omega) hP

/-- Ferroni–Morales–Panova Conjecture 7.10, for every shifted skew diagram,
including empty diagrams and empty rows, and every coefficient of its
ordinary weak order polynomial. -/
theorem conjecture_7_10 (S:RawShape)(P:ℚ[X])(hP:S.IsOrderPolynomial P)(j:ℕ):
    0≤P.coeff j :=
  RawShape.all_nonnegative_of_connected connected_linear S hP j

/-- The order polynomial exists and all of its coefficients are nonnegative. -/
theorem conjecture_7_10_exists (S:RawShape):
    ∃ P:ℚ[X],S.IsOrderPolynomial P ∧ ∀ j:ℕ,0≤P.coeff j := by
  obtain ⟨P,hP⟩:=S.orderPolynomial_exists
  exact ⟨P,hP,conjecture_7_10 S P hP⟩

#print axioms conjecture_7_10
#print axioms conjecture_7_10_exists
end
end FMPShifted
