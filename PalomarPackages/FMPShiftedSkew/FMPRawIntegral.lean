module
public import FMPRawShape
public import FMPPosetIntegral
@[expose] public section
namespace FMPShifted
open Polynomial Finset FMPCoproduct
noncomputable section

theorem RawShape.skew_card (S:RawShape):Nat.card S.Cell=S.skewSubset.card := by
  rw [←Nat.card_congr S.skewEquiv]
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

theorem RawShape.omega_eq (S:RawShape){P:ℚ[X]}(hP:S.IsOrderPolynomial P):
    P=omegaPoly (@Shape.cellLE S.outerShape) S.skewSubset := by
  apply FMPAlgebra.eval_nat_ext
  intro t
  rw [hP,omegaPoly_eval]
  exact_mod_cast (Nat.card_congr (S.mapsEquiv t)).symm

theorem RawShape.scaled_integral (S:RawShape){P:ℚ[X]}(hP:S.IsOrderPolynomial P)(j:ℕ):
    ∃ z:ℤ,((Nat.card S.Cell).factorial:ℚ)*P.coeff j=z := by
  rw [S.omega_eq hP,S.skew_card]
  exact FMPCoproduct.scaled_integral (@Shape.cellLE S.outerShape) S.skewSubset j

/-- The literal nonnegative integral coefficients assertion in FMP Conjecture 7.10. -/
theorem RawShape.scaled_nonnegative_integral_of_connected
    (hlin:∀ T:Shape,T.Connected→0<T.n→∀ P:ℚ[X],T.IsOrderPolynomial P→0≤P.coeff 1)
    (S:RawShape){P:ℚ[X]}(hP:S.IsOrderPolynomial P)(j:ℕ):
    ∃ z:ℕ,((Nat.card S.Cell).factorial:ℚ)*P.coeff j=z := by
  obtain ⟨z,hz⟩:=S.scaled_integral hP j
  have hpos:P.coeff j≥0:=RawShape.all_nonnegative_of_connected hlin S hP j
  have hznon:0≤z := by
    exact_mod_cast (show (0:ℚ)≤(z:ℚ) by rw [←hz]; positivity)
  refine ⟨z.toNat,?_⟩
  rw [hz]
  exact_mod_cast (Int.toNat_of_nonneg hznon).symm

#print axioms RawShape.scaled_nonnegative_integral_of_connected
end
end FMPShifted
