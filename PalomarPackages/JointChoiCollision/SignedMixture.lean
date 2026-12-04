module
public import RowBorn
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section
namespace C19
noncomputable section
open Finset Complex MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 600000
variable {J X : Type} [Fintype J] [MeasurableSpace X]

/-- Positive part of a finite real combination of measures. Negative
coefficients are kept separately; no positivity is assumed of the residues. -/
def posMix (c:J→ℝ) (μ:J→Measure X) : Measure X :=
  Measure.sum (fun j => (Real.toNNReal (c j)) • μ j)

instance posMix_finite (c:J→ℝ) (μ:J→Measure X) [∀j,IsFiniteMeasure (μ j)] :
    IsFiniteMeasure (posMix c μ) := by unfold posMix; infer_instance

theorem re_pos_sub_neg (x:ℝ) :
    ((Real.toNNReal x:NNReal):ℝ)-((Real.toNNReal (-x):NNReal):ℝ)=x := by
  by_cases hx:0 ≤ x
  · simp [Real.coe_toNNReal,max_eq_right hx,max_eq_left (neg_nonpos.mpr hx)]
  · have hx' : x≤0 := le_of_not_ge hx
    simp [Real.coe_toNNReal,max_eq_left hx',max_eq_right (neg_nonneg.mpr hx')]

theorem char_integrable (μ:Measure PairSpace) [IsFiniteMeasure μ] (t:PairSpace) :
    Integrable (fun x:PairSpace=>Complex.exp (↑(⟪x,t⟫_ℝ)*Complex.I)) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall fun x => by simp [Complex.norm_exp,Complex.mul_re]

theorem char_add (μ ν:Measure PairSpace) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t:PairSpace) :
    charFun (μ+ν) t=charFun μ t+charFun ν t := by
  simp only [charFun_apply]
  rw [integral_add_measure (char_integrable μ t) (char_integrable ν t)]

theorem char_posMix (c:J→ℝ) (μ:J→Measure PairSpace) [∀j,IsFiniteMeasure (μ j)] (t:PairSpace) :
    charFun (posMix c μ) t=
      ∑ j, ((Real.toNNReal (c j):NNReal):ℝ) • charFun (μ j) t := by
  unfold posMix
  rw [charFun_apply,integral_sum_measure (char_integrable _ t),tsum_fintype]
  simp [integral_smul_nnreal_measure,NNReal.smul_def,charFun_apply]

theorem signed_measure_identity (c:J→ℝ) (ρ:Measure PairSpace) (μ:J→Measure PairSpace)
    [IsFiniteMeasure ρ] [∀j,IsFiniteMeasure (μ j)]
    (h:∀t, charFun ρ t=∑j,(c j:ℂ)*charFun (μ j) t) :
    ρ+posMix (fun j=>-c j) μ=posMix c μ := by
  apply Measure.ext_of_charFun
  funext t
  rw [char_add,char_posMix,char_posMix,h]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.real_smul]
  have hc : (c j:ℂ)+((Real.toNNReal (-c j):NNReal):ℝ) =
      ((Real.toNNReal (c j):NNReal):ℝ) := by
    have hr := re_pos_sub_neg (c j)
    have he : c j+((Real.toNNReal (-c j):NNReal):ℝ)=((Real.toNNReal (c j):NNReal):ℝ) := by linarith
    exact_mod_cast he
  rw [← add_mul,hc]

theorem rowBorn_add (ρ σ:Measure PairSpace) :
    rowBorn (ρ+σ)=rowBorn ρ+rowBorn σ := by
  unfold rowBorn
  rw [withDensity_add_measure,Measure.map_add _ _ rowFraction_measurable]

theorem rowBorn_posMix (c:J→ℝ) (μ:J→Measure PairSpace) :
    rowBorn (posMix c μ)=posMix c (fun j=>rowBorn (μ j)) := by
  unfold rowBorn posMix
  rw [withDensity_sum,Measure.map_sum rowFraction_measurable.aemeasurable]
  congr 1
  funext j
  change Measure.map rowFraction ((((Real.toNNReal (c j):NNReal):ℝ≥0∞) • μ j).withDensity rowWeight) =
    (Real.toNNReal (c j)) • Measure.map rowFraction ((μ j).withDensity rowWeight)
  rw [withDensity_smul_measure,Measure.map_smul _ rowFraction_measurable.aemeasurable,Measure.coe_nnreal_smul]

theorem posMix_real (c:J→ℝ) (μ:J→Measure X) [∀j,IsFiniteMeasure (μ j)]
    (s:Set X) (hs:MeasurableSet s) :
    (posMix c μ s).toReal=∑j,((Real.toNNReal (c j):NNReal):ℝ)*(μ j s).toReal := by
  unfold posMix
  rw [Measure.sum_apply _ hs,tsum_fintype,ENNReal.toReal_sum (fun i _=>measure_ne_top _ _)]
  apply Finset.sum_congr rfl
  intro j _
  simp [smul_apply,ENNReal.toReal_mul]

theorem signed_born_formula (c:J→ℝ) (ρ:Measure PairSpace) (μ:J→Measure PairSpace)
    [IsFiniteMeasure ρ] [∀j,IsFiniteMeasure (μ j)]
    [IsFiniteMeasure (rowBorn ρ)] [∀j,IsFiniteMeasure (rowBorn (μ j))]
    (h:∀t,charFun ρ t=∑j,(c j:ℂ)*charFun (μ j) t) (s:Set ℝ) (hs:MeasurableSet s) :
    (rowBorn ρ s).toReal = ∑j,c j*(rowBorn (μ j) s).toReal := by
  have he := congrArg rowBorn (signed_measure_identity c ρ μ h)
  rw [rowBorn_add,rowBorn_posMix,rowBorn_posMix] at he
  have hev := congrArg (fun m:Measure ℝ=>(m s).toReal) he
  simp only [add_apply] at hev
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      posMix_real _ _ s hs,posMix_real _ _ s hs] at hev
  have hs' : (∑ j, ((Real.toNNReal (c j):NNReal):ℝ)*(rowBorn (μ j) s).toReal) -
      (∑ j, ((Real.toNNReal (-c j):NNReal):ℝ)*(rowBorn (μ j) s).toReal)
        =∑ j,c j*(rowBorn (μ j) s).toReal := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_mul,re_pos_sub_neg]
  linarith

#print axioms signed_measure_identity
#print axioms signed_born_formula
end
end C19
