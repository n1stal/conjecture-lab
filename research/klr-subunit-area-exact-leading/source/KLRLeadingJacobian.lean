module
public import KLRPolynomialBase
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

namespace KLR2025
open Polynomial Complex MeasureTheory Set
open scoped BigOperators Classical ENNReal

/-- Multiplication by an actual complex derivative, as a real differential. -/
def complexMulReal (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ

@[simp] theorem complexMulReal_apply (a z : ℂ) :
    complexMulReal a z = z*a := by
  simp [complexMulReal, smul_eq_mul]

theorem complexMulReal_det (a : ℂ) :
    (complexMulReal a).det = ‖a‖^2 := by
  change LinearMap.det ((complexMulReal a).toLinearMap) = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI]
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (complexMulReal a).toLinearMap = !![a.re,-a.im;a.im,a.re] := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI,
      ContinuousLinearMap.coe_coe, complexMulReal_apply,
      Complex.coe_basisOneI_repr, Complex.mul_re, Complex.mul_im,
      Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
    fin_cases i <;> fin_cases j <;> simp
  rw [hmat,Matrix.det_fin_two,← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  <;> ring

theorem polynomial_real_fderiv (P : Polynomial ℂ) (z : ℂ) :
    HasFDerivAt P.eval (complexMulReal (P.derivative.eval z)) z := by
  exact (P.hasDerivAt z).hasFDerivAt.restrictScalars ℝ

/-- At every noncritical point the actual polynomial is injective in an open
neighborhood. -/
theorem polynomial_locally_injOn (P : Polynomial ℂ) {z : ℂ}
    (hz : P.derivative.eval z ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ Set.InjOn P.eval U := by
  let H := ((P.hasStrictDerivAt z).hasStrictFDerivAt_equiv hz).toOpenPartialHomeomorph P.eval
  refine ⟨H.source,H.open_source,?_,?_⟩
  · exact HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  · exact H.injOn

end KLR2025
