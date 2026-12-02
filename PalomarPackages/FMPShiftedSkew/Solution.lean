module
public import FMPFinal
public import FMPRawIntegral
public import FMPRawFilling
@[expose] public section
namespace FMPShifted
open Finset Polynomial
noncomputable section

/-- Literal factorial-scaled assertion of Ferroni--Morales--Panova
Conjecture 7.10 for the whole shifted-skew class. -/
theorem conjecture_7_10_scaled_exact (S:RawShape) (P:ℚ[X])
    (hP:S.IsOrderPolynomial P) (j:ℕ):
    ∃ z:ℕ, ((Nat.card S.Cell).factorial:ℚ)*P.coeff j=z := by
  exact RawShape.scaled_nonnegative_integral_of_connected connected_linear S hP j

/-- The actual counting polynomial exists and all factorial-scaled coefficients
are nonnegative integers. -/
theorem conjecture_7_10_exists_exact (S:RawShape):
    ∃ P:ℚ[X], S.IsOrderPolynomial P ∧
      ∀ j:ℕ, ∃ z:ℕ, ((Nat.card S.Cell).factorial:ℚ)*P.coeff j=z := by
  obtain ⟨P,hP⟩:=S.orderPolynomial_exists
  exact ⟨P,hP,conjecture_7_10_scaled_exact S P hP⟩

#print axioms conjecture_7_10_scaled_exact
#print axioms conjecture_7_10_exists_exact
end
end FMPShifted
