module
public import GaussianRows
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace C19
noncomputable section
open Matrix Finset Complex MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder RealInnerProductSpace InnerProductSpace NNReal
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 600000
variable {I : Type} [Fintype I] [DecidableEq I]

theorem gaussian_sq_integral :
    ∫ x : ℝ, x^2 ∂gaussianReal 0 1 = 1 := by
  have hv := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral (by fun_prop)] at hv
  simpa using hv

theorem gaussian_sq_integrable : Integrable (fun x:ℝ=>x^2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ:=0) (v:=1) 2).integrable_sq

theorem squareCoord_integrable (c : Coordinates I) :
    Integrable (fun g : Noise I=> (g c)^2) (gaussianLaw I) := by
  rw [gaussianLaw,← map_pi_eq_stdGaussian,integrable_map_measure (by fun_prop) (by fun_prop)]
  exact integrable_comp_eval (μ:=fun _ : Coordinates I => gaussianReal 0 1)
    (i:=c) (f:=fun x : ℝ=>x^2) gaussian_sq_integrable

theorem squareCoord_integral (c : Coordinates I) :
    ∫ g : Noise I, (g c)^2 ∂gaussianLaw I = 1 := by
  rw [gaussianLaw,← map_pi_eq_stdGaussian,integral_map (by fun_prop) (by fun_prop)]
  simpa using (integral_comp_eval (μ:=fun _ : Coordinates I => gaussianReal 0 1)
    (i:=c) (f:=fun x:ℝ=>x^2) (by fun_prop)).trans gaussian_sq_integral

theorem rowNorm_nonneg (weights : Qubit→I→ℝ) (hw:∀a i,0 ≤ weights a i)
    (g:Noise I) (a:Qubit) : 0 ≤ rowNorm weights g a := by
  rw [rowNorm_apply]
  apply Finset.sum_nonneg
  intro i _
  exact div_nonneg (mul_nonneg (hw a i) (add_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num)

theorem rowNorm_integrable (weights : Qubit→I→ℝ) (a:Qubit) :
    Integrable (fun g : Noise I=>rowNorm weights g a) (gaussianLaw I) := by
  simp only [rowNorm_apply]
  apply integrable_finsetSum
  intro i _
  exact (((squareCoord_integrable (a,i,0)).add (squareCoord_integrable (a,i,1))).const_mul
    (weights a i)).div_const 2

theorem rowNorm_integral (weights : Qubit→I→ℝ) (a:Qubit) :
    ∫ g : Noise I, rowNorm weights g a ∂gaussianLaw I = ∑ i, weights a i := by
  simp only [rowNorm_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_div,integral_const_mul,integral_add (squareCoord_integrable _) (squareCoord_integrable _),
      squareCoord_integral,squareCoord_integral]
    ring
  · intro i _
    exact (((squareCoord_integrable (a,i,0)).add (squareCoord_integrable (a,i,1))).const_mul
      (weights a i)).div_const 2

def rowIntensity (v : PairSpace) : ℝ := (v 0+v 1)/2
def rowWeight (v : PairSpace) : ℝ≥0∞ := ENNReal.ofReal (rowIntensity v)
def rowFraction (v : PairSpace) : ℝ :=
  if 0 < rowIntensity v then v 0/(v 0+v 1) else 1/2
def rowBorn (μ : Measure PairSpace) : Measure ℝ :=
  (μ.withDensity rowWeight).map rowFraction

@[fun_prop] theorem rowIntensity_measurable : Measurable rowIntensity := by
  unfold rowIntensity
  fun_prop
@[fun_prop] theorem rowWeight_measurable : Measurable rowWeight :=
  ENNReal.measurable_ofReal.comp rowIntensity_measurable
@[fun_prop] theorem rowFraction_measurable : Measurable rowFraction := by
  unfold rowFraction
  apply Measurable.ite (measurableSet_lt measurable_const rowIntensity_measurable)
  · fun_prop
  · exact measurable_const

theorem rowBorn_mass (weights : Qubit→I→ℝ) (hw:∀a i,0 ≤ weights a i) :
    rowBorn (rowLaw weights) Set.univ =
      ENNReal.ofReal (((∑ i, weights 0 i)+(∑ i, weights 1 i))/2) := by
  unfold rowBorn
  rw [Measure.map_apply rowFraction_measurable MeasurableSet.univ,Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ,rowLaw]
  rw [lintegral_map rowWeight_measurable (rowNorm_measurable weights)]
  unfold rowWeight rowIntensity
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_div,integral_add (rowNorm_integrable weights 0) (rowNorm_integrable weights 1),
      rowNorm_integral,rowNorm_integral]
  · exact ((rowNorm_integrable weights 0).add (rowNorm_integrable weights 1)).div_const 2
  · exact Filter.Eventually.of_forall fun g => div_nonneg
      (add_nonneg (rowNorm_nonneg weights hw g 0) (rowNorm_nonneg weights hw g 1)) (by norm_num)

theorem rowBorn_finite (weights : Qubit→I→ℝ) (hw:∀a i,0 ≤ weights a i) :
    IsFiniteMeasure (rowBorn (rowLaw weights)) := ⟨by rw [rowBorn_mass weights hw]; exact ENNReal.ofReal_lt_top⟩

theorem ginibre_normSq (g : Noise I) (a:Qubit) (i:I) :
    Complex.normSq (ginibre g a i)=((g (a,i,0))^2+(g (a,i,1))^2)/2 := by
  rw [Complex.normSq_apply,ginibre_re,ginibre_im]
  have hs:Real.sqrt 2≠0:=Real.sqrt_ne_zero'.mpr (by norm_num)
  have hss:(Real.sqrt 2)^2=2:=Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [hss]

theorem raw_diagonal_re (p:I→ℝ) (g:Noise I) (a:Qubit) :
    (rawState (Matrix.diagonal fun i=>(p i:ℂ)) g a a).re =
      rowNorm (fun _=>p) g a/2 := by
  unfold rawState
  simp only [Matrix.smul_apply,smul_eq_mul,mul_diag_adj_entry]
  rw [Complex.mul_re]
  norm_num [Complex.re_sum]
  have he : (∑ x : I, ((ginibre g a x).re*p x*(ginibre g a x).re+
      (ginibre g a x).im*p x*(ginibre g a x).im)) =
      ∑ i : I, p i*((g (a,i,0))^2+(g (a,i,1))^2)/2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [ginibre_re,ginibre_im]
    have hs : Real.sqrt 2≠0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hss : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    field_simp
    rw [hss]
    ring
  rw [he]
  ring

theorem intensity_diagonal (p:I→ℝ) (g:Noise I) :
    intensity (Matrix.diagonal fun i=>(p i:ℂ)) g = rowIntensity (rowNorm (fun _=>p) g) := by
  simp only [intensity,Matrix.trace,Matrix.diag_apply,Complex.re_sum,Fin.sum_univ_two,Complex.add_re,
    raw_diagonal_re,rowIntensity]
  ring

def diagonalObs (X:QOp) : ℝ := (X 0 0).re
@[fun_prop] theorem diagonalObs_measurable : Measurable diagonalObs :=
  Complex.measurable_re.comp Matrix.measurable_apply

theorem diagonal_conditional (p:I→ℝ) (g:Noise I) :
    diagonalObs (conditionalState (Matrix.diagonal fun i=>(p i:ℂ)) g)=
      rowFraction (rowNorm (fun _=>p) g) := by
  unfold conditionalState rowFraction diagonalObs
  rw [intensity_diagonal]
  by_cases hg : 0 < rowIntensity (rowNorm (fun _=>p) g)
  · have hv : rowNorm (fun _=>p) g 0 + rowNorm (fun _=>p) g 1 ≠ 0 := by
      unfold rowIntensity at hg
      linarith
    simp only [hg,ite_true]
    simp only [Matrix.smul_apply,smul_eq_mul,← Complex.ofReal_inv,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      raw_diagonal_re,rowIntensity]
    field_simp [hv]
  · simp only [hg,ite_false]
    norm_num [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,Complex.mul_re,Complex.div_re,
      Complex.mul_im]

theorem born_diagonal_row (p:I→ℝ) :
    (bornLaw (Matrix.diagonal fun i=>(p i:ℂ))).map diagonalObs =
      rowBorn (rowLaw (fun _=>p)) := by
  unfold bornLaw rowBorn rowLaw
  rw [Measure.map_map diagonalObs_measurable (conditionalState_measurable _)]
  have he : diagonalObs ∘ conditionalState (Matrix.diagonal fun i=>(p i:ℂ)) =
      rowFraction ∘ rowNorm (fun _=>p) := by funext g; exact diagonal_conditional p g
  rw [he,← Measure.map_map rowFraction_measurable (rowNorm_measurable _)]
  have hm := map_with_weight (gaussianLaw I) (rowNorm (fun _=>p))
    (rowNorm_measurable _) rowWeight rowWeight_measurable
  have hf : rowWeight ∘ rowNorm (fun _=>p) =
      (fun g : Noise I => ENNReal.ofReal (intensity (Matrix.diagonal fun i=>(p i:ℂ)) g)) := by
    funext g
    rw [intensity_diagonal]
    rfl
  rw [hf] at hm
  exact congrArg (Measure.map rowFraction) hm

#print axioms rowBorn_mass
#print axioms born_diagonal_row
end
end C19
