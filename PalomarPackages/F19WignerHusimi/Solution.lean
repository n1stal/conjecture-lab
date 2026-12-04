module

public import F19Proof
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace F19Registry
noncomputable section
open MeasureTheory Complex Finset
open scoped BigOperators ENNReal ComplexConjugate

/-- Actual normalized pure wavefunctions on R^m, physical position-space
Wigner and coherent-state integrals, and the exact multimode sharp constant.
Every m≥3 has a strict counterexample. The equivalent universal inequality
is false in every such dimension. No unverified model constant occurs in
the statement, and all observations used are integrable. -/
theorem palomar_main_result (m : ℕ) (hm : 3 ≤ m) :
    let Pos : Type := Fin m → ℝ
    let Phase : Type := Fin m → ℝ×ℝ
    let Wave : Type := Pos → ℂ
    let position : Phase → Pos := fun r i => (r i).1
    let momentum : Phase → Pos := fun r i => (r i).2
    let realDot : Pos → Pos → ℝ := fun x y => ∑ i, x i*y i
    let posSq : Pos → ℝ := fun x => realDot x x
    let fourthRoot : ℝ → ℝ := fun x => Real.sqrt (Real.sqrt x)
    let vacuum : Pos → ℂ := fun y =>
      (((fourthRoot Real.pi)^m)⁻¹:ℂ)*Complex.exp (-(posSq y:ℂ)/2)
    let coherent : Phase → Pos → ℂ := fun r y =>
      Complex.exp (Complex.I*(realDot (momentum r)
        (y-(1/2:ℝ) • position r):ℂ))*vacuum (y-position r)
    let coherentAmp : Wave → Phase → ℂ := fun f r =>
      ∫ y:Pos, star (coherent r y)*f y
    let crossWigner : Wave → Wave → Phase → ℂ := fun f g r =>
      ((Real.pi:ℂ)^m)⁻¹ * ∫ y:Pos,
        Complex.exp (2*Complex.I*(realDot (momentum r) y:ℂ))*
          star (f (position r+y))*g (position r-y)
    let husimi : Wave → Phase → ℝ := fun f r =>
      ((2*Real.pi)^m)⁻¹*‖coherentAmp f r‖^2
    let husimiMass : Wave → ℝ := fun f => ∫ r:Phase, Real.sqrt (husimi f r)
    let wignerNorm : Wave → ℝ := fun f => ∫ r:Phase, ‖crossWigner f f r‖
    let physical : Wave → Prop := fun f =>
      Measurable f ∧ Integrable (fun y=>‖f y‖^2) ∧ (∫ y:Pos, ‖f y‖^2)=1
    let finiteObservation : Wave → Prop := fun f =>
      Integrable (fun r=>‖coherentAmp f r‖) ∧
        Integrable (fun r=>‖crossWigner f f r‖)
    (∃ f:Wave, physical f ∧ finiteObservation f ∧
      ((8*Real.pi)^m)⁻¹*husimiMass f^2 < wignerNorm f) ∧
    (¬ ∀ f:Wave, physical f → finiteObservation f →
      wignerNorm f ≤ ((8*Real.pi)^m)⁻¹*husimiMass f^2) :=
  by
    change F19.ExplicitCounterexample m ∧ ¬ F19.SharpMultimode m
    exact ⟨F19.sharp_multimode_counterexample m hm,
      F19.sharp_multimode_false m hm⟩

#print axioms palomar_main_result

end
end F19Registry
