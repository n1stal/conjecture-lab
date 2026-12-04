module

public import F16Proof
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace F16Registry
noncomputable section
open MeasureTheory Complex Filter Set
open scoped BigOperators ENNReal ComplexConjugate RealInnerProductSpace ComplexInnerProductSpace

/-- The literal physical Wigner-positive countable spectral density model, and
uniform positive additive Shannon and subquadratic Rényi entropy margins in all bosonic dimensions.
All state and integral predicates are expanded in the compared type. -/
theorem palomar_main_result (m : ℕ) (hm : 0 < m) :
    let Pos : Type := EuclideanSpace ℝ (Fin m)
    let Phase : Type := WithLp 2 (Pos × Pos)
    ∀ (wave : ℕ → Pos → ℂ) (weight : ℕ → ℝ),
      (∀ i, Measurable (wave i)) →
      (∀ i, MemLp (wave i) 2 (volume : Measure Pos)) →
      (∀ i, (∫ x : Pos, ‖wave i x‖^2) = 1) →
      (∀ i j, i ≠ j → (∫ x : Pos, star (wave i x)*wave j x) = 0) →
      (∀ i, 0 ≤ weight i) →
      HasSum weight 1 →
      let W : Phase → ℝ := fun r =>
        (Real.pi^m)⁻¹ * ∑' i, weight i *
          (∫ u : Pos, Complex.exp ((2*inner ℝ u (WithLp.snd r) : ℝ)*Complex.I) *
            star (wave i (WithLp.fst r+u))*wave i (WithLp.fst r-u)).re
      (∀ r, 0 ≤ W r) →
      (ENNReal.ofReal ((m : ℝ)*Real.log (2*Real.pi)+1/960) <
        ∫⁻ r : Phase, ENNReal.ofReal (-(W r)*Real.log (W r))) ∧
      (∀ α : ℝ, 0 < α → α < 2 →
        let lower := (m : ℝ)*Real.log (2*Real.pi)+(2-α)/4000
        if α=1 then ENNReal.ofReal lower <
          ∫⁻ r : Phase, ENNReal.ofReal (-(W r)*Real.log (W r))
        else if α<1 then ENNReal.ofReal (Real.exp ((1-α)*lower)) <
          ∫⁻ r : Phase, ENNReal.ofReal (Real.rpow (W r) α)
        else (∫⁻ r : Phase, ENNReal.ofReal (Real.rpow (W r) α)) <
          ENNReal.ofReal (Real.exp ((1-α)*lower))) :=
  by
    dsimp only
    intro wave weight hwmeas hwm hwq horth hweight hsum hpositive
    let ρ : F16.DensitySpectrum m :=
      { wave := wave
        weight := weight
        wave_meas := hwmeas
        wave_mem := hwm
        wave_sq := hwq
        wave_orthogonal := horth
        weight_nonneg := hweight
        weight_sum := hsum }
    have hρ : F16.WignerPositive ρ := by
      intro r
      exact hpositive r
    exact ⟨F16.uniform_shannon_gap_960 m hm ρ hρ, F16.uniform_renyi_gap m hm ρ hρ⟩

#print axioms palomar_main_result

end
end F16Registry
