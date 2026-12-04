module

public import InnerProof
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace InnerRegistry

/-- Literal published Appendix B counterexample: true normalized real phase
function, true pointwise convolution and negative inverse-Weyl quadratic
on a compact smooth test wave. No imported proof or model constant occurs
in the theorem type. -/
theorem palomar_main_result :
    ∃ (G : ℝ×ℝ → ℝ) (a : ℝ → ℂ),
      Integrable G ∧
      (∫ z : ℝ×ℝ,G z)=1 ∧
      ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      (∀ x : ℝ, Integrable (fun p : ℝ => G (x,p))) ∧
      (∀ z : ℝ×ℝ, Integrable (fun w : ℝ×ℝ => G w*G (z-w))) ∧
      (∀ z : ℝ×ℝ, (∫ w : ℝ×ℝ,G w*G (z-w))=
        (2*Real.pi)/4 * G (z.1/2,z.2/2)^2) ∧
      (∀ u v : ℝ, Integrable (fun p : ℝ =>
        Complex.exp (((p*(u-v):ℝ):ℂ)*Complex.I) *
          (G ((u+v)/2,p):ℂ))) ∧
      Integrable (fun z : ℝ×ℝ =>
        star (a z.1) * (∫ p : ℝ,
          Complex.exp (((p*(z.1-z.2):ℝ):ℂ)*Complex.I) *
            (G ((z.1+z.2)/2,p):ℂ)) * a z.2) ∧
      (∫ u : ℝ, ∫ v : ℝ, star (a u) *
        (∫ p : ℝ, Complex.exp (((p*(u-v):ℝ):ℂ)*Complex.I) *
          (G ((u+v)/2,p):ℂ)) * a v) = -1 :=
  by exact InnerInterference.appendixB_raw_counterexample

#print axioms palomar_main_result

end InnerRegistry
