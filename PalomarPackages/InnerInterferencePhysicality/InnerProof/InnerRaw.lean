module

public import InnerProof.InnerCounterexample

@[expose] public section

/-! Literal surface theorem. No occurrence of the proof's packet, sign,
Fcomplex, inverseKernel, or WeylPositive definitions in the statement. -/
noncomputable section
open MeasureTheory
open scoped ContDiff

namespace InnerInterference

/-- Negative answer to Van Herstraeten--Cerf (PRA 112, 062207 (2025)),
Appendix B. The scale is the two-dimensional dilation
L₂[g](x,p)=g(x/2,p/2)/4. The last expression is the actual inverse-Weyl
quadratic form on a genuine compact smooth test function. -/
theorem appendixB_raw_counterexample :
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
          (G ((u+v)/2,p):ℂ)) * a v) = -1 := by
  refine ⟨F,testWave.f,F_integrable,F_mass,testWave.smooth,testWave.compact,
    F_fibre_integrable,F_convolution_integrable,F_inner_identity,?_,?_,?_⟩
  · intro u v
    simpa only [phaseExp] using inverse_F_fibre_integrable u v
  · simpa only [inverseKernel,phaseExp] using negative_test_joint_integrable
  · simpa only [weylQuadratic,inverseKernel,phaseExp] using negative_weyl_quadratic

#print axioms InnerInterference.appendixB_raw_counterexample
#print axioms InnerInterference.W_cross_convolution
#print axioms InnerInterference.inverseW
#print axioms InnerInterference.partial_integrable

end InnerInterference
