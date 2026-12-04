module
public import SignedMixture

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

def pairWeights (a b:ℝ) : Qubit→Unit→ℝ := fun i _ => if i=0 then a else b

def pairLaw (a b:ℝ) : Measure PairSpace := rowLaw (pairWeights a b)

instance pairLaw_prob (a b:ℝ) : IsProbabilityMeasure (pairLaw a b) := by unfold pairLaw; infer_instance

theorem pairLaw_char (a b:ℝ) (t:PairSpace) :
    charFun (pairLaw a b) t = (1-((a*t 0:ℝ):ℂ)*Complex.I)⁻¹*
        (1-((b*t 1:ℝ):ℂ)*Complex.I)⁻¹ := by
  rw [pairLaw,rowLaw_char,Fin.prod_univ_two]
  simp [pairWeights]

theorem pairWeights_nonneg {a b:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) : ∀i j,0 ≤ pairWeights a b i j := by
  intro i j
  unfold pairWeights
  split <;> assumption

theorem pairBorn_mass (a b:ℝ) (ha:0 ≤ a) (hb:0 ≤ b) :
    rowBorn (pairLaw a b) Set.univ = ENNReal.ofReal ((a+b)/2) := by
  rw [pairLaw,rowBorn_mass _ (pairWeights_nonneg ha hb)]
  simp [pairWeights]

theorem pairBorn_finite (a b:ℝ) (ha:0 ≤ a) (hb:0 ≤ b) :
    IsFiniteMeasure (rowBorn (pairLaw a b)) := ⟨by rw [pairBorn_mass a b ha hb]; exact ENNReal.ofReal_lt_top⟩

theorem pairLaw_scale (a b:ℝ) (hb:0 < b) :
    pairLaw a b = (pairLaw (a/b) 1).map (b • ·) := by
  unfold pairLaw rowLaw
  rw [Measure.map_map (by fun_prop) (rowNorm_measurable _)]
  congr 1
  funext g
  ext i
  change (rowNorm (pairWeights a b) g) i = b*(rowNorm (pairWeights (a/b) 1) g) i
  simp only [rowNorm_apply,Fintype.sum_unique,pairWeights]
  by_cases hi : i=0 <;> simp only [hi,ite_true,ite_false]
  · field_simp [hb.ne']
  · ring

theorem rowIntensity_scale (b:ℝ) (v:PairSpace) :
    rowIntensity (b • v) = b*rowIntensity v := by
  unfold rowIntensity
  change (b*v 0+b*v 1)/2=b*((v 0+v 1)/2)
  ring

theorem rowFraction_scale {b:ℝ} (hb:0 < b) (v:PairSpace) :
    rowFraction (b • v) = rowFraction v := by
  unfold rowFraction
  rw [rowIntensity_scale]
  by_cases hv:0 < rowIntensity v
  · simp only [mul_pos hb hv,hv,ite_true]
    change (b*v 0)/(b*v 0+b*v 1)=v 0/(v 0+v 1)
    have h : v 0+v 1 ≠ 0 := by unfold rowIntensity at hv; linarith
    rw [← mul_add,mul_div_mul_left _ _ hb.ne']
  · have h : ¬0 < b*rowIntensity v := not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt hv))
    simp only [h,hv,ite_false]

theorem rowWeight_scale {b:ℝ} (hb:0 < b) (v:PairSpace) :
    rowWeight (b • v)=ENNReal.ofReal b*rowWeight v := by
  rw [rowWeight,rowIntensity_scale,ENNReal.ofReal_mul hb.le]
  rfl

theorem pairBorn_scale (a b:ℝ) (hb:0 < b) :
    rowBorn (pairLaw a b) = ENNReal.ofReal b • rowBorn (pairLaw (a/b) 1) := by
  rw [pairLaw_scale a b hb]
  unfold rowBorn
  let f : PairSpace→PairSpace := (b • ·)
  have hf : Measurable f := by unfold f; fun_prop
  change (((pairLaw (a/b) 1).map f).withDensity rowWeight).map rowFraction = _
  rw [← map_with_weight _ f hf rowWeight rowWeight_measurable,
    Measure.map_map rowFraction_measurable hf]
  have hw : rowWeight ∘ f = ENNReal.ofReal b • rowWeight := by
    funext v
    exact rowWeight_scale hb v
  have hg : rowFraction ∘ f = rowFraction := by
    funext v
    exact rowFraction_scale hb v
  rw [hw,hg,withDensity_smul _ rowWeight_measurable,Measure.map_smul _ rowFraction_measurable.aemeasurable]

theorem pairBorn_scale_real (a b:ℝ) (hb:0 < b) (A:Set ℝ) :
    (rowBorn (pairLaw a b) A).toReal =
      b*(rowBorn (pairLaw (a/b) 1) A).toReal := by
  rw [pairBorn_scale a b hb,smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hb.le]

#print axioms pairLaw_char
#print axioms pairBorn_scale
end
end C19
