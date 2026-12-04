module
public import BornInvariant
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi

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

def quadChar (t : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (((t:ℂ)*Complex.I)*(x:ℂ)^2/2) ∂gaussianReal 0 1

theorem quadChar_sq (t : ℝ) : quadChar t ^2 = (1-(t:ℂ)*Complex.I)⁻¹ := by
  let b : ℂ := (1-(t:ℂ)*Complex.I)/2
  have hb : 0<b.re := by
    unfold b
    norm_num [Complex.div_re,Complex.mul_re,Complex.mul_im]
  have hs : 0<Real.sqrt (2*Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hf (x : ℝ) :
      gaussianPDFReal 0 1 x • Complex.exp (((t:ℂ)*Complex.I)*(x:ℂ)^2/2)
       = ((Real.sqrt (2*Real.pi):ℂ))⁻¹ * Complex.exp (-b*(x:ℂ)^2) := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [mul_assoc,← Complex.exp_add]
    congr 2
    unfold b
    ring
  unfold quadChar
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0)]
  simp_rw [hf]
  rw [integral_const_mul,mul_pow,integral_gaussian_sq_complex hb]
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : ((Real.sqrt (2*Real.pi):ℂ))^2=2*(Real.pi:ℂ) := by
    exact_mod_cast (Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*Real.pi))
  rw [inv_pow,h2]
  unfold b
  have ht : (1-(t:ℂ)*Complex.I)≠0 := by
    intro hz
    have he := congrArg Complex.re hz
    simp [Complex.mul_re] at he
  field_simp [hp,ht]

abbrev PairSpace := EuclideanSpace ℝ Qubit
variable {I : Type} [Fintype I] [DecidableEq I]

def rowNorm (weights : Qubit→I→ℝ) (g : Noise I) : PairSpace :=
  WithLp.toLp 2 (fun a => ∑ i, weights a i*((g (a,i,0))^2+(g (a,i,1))^2)/2)

@[simp] theorem rowNorm_apply (weights : Qubit→I→ℝ) (g : Noise I) (a : Qubit) :
    rowNorm weights g a = ∑ i, weights a i*((g (a,i,0))^2+(g (a,i,1))^2)/2 := rfl

@[fun_prop] theorem rowNorm_measurable (weights : Qubit→I→ℝ) :
    Measurable (rowNorm weights) := by
  unfold rowNorm
  apply (MeasurableEquiv.toLp 2 (Qubit→ℝ)).measurable.comp
  apply Measurable.of_eval
  intro a
  fun_prop

def rowLaw (weights : Qubit→I→ℝ) : Measure PairSpace :=
  (gaussianLaw I).map (rowNorm weights)

instance rowLaw_prob (weights : Qubit→I→ℝ) : IsProbabilityMeasure (rowLaw weights) := by
  unfold rowLaw
  have : IsProbabilityMeasure (gaussianLaw I) := by unfold gaussianLaw; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (rowNorm_measurable weights).aemeasurable).mpr inferInstance

theorem rowChar_point (weights : Qubit→I→ℝ) (t : PairSpace) (g : Coordinates I→ℝ) :
    Complex.exp (↑(⟪rowNorm weights (WithLp.toLp 2 g),t⟫_ℝ)*Complex.I) =
      ∏ j : Coordinates I, Complex.exp
        (((weights j.1 j.2.1*t j.1:ℝ):ℂ)*Complex.I * (g j:ℂ)^2/2) := by
  rw [← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,star_trivial,
    rowNorm_apply,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_ofNat,Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  ring

theorem rowLaw_char (weights : Qubit→I→ℝ) (t : PairSpace) :
    charFun (rowLaw weights) t =
      ∏ a : Qubit, ∏ i : I, (1-((weights a i*t a:ℝ):ℂ)*Complex.I)⁻¹ := by
  unfold rowLaw
  rw [charFun_apply,integral_map (rowNorm_measurable weights).aemeasurable (by fun_prop)]
  rw [gaussianLaw,← map_pi_eq_stdGaussian,integral_map (by fun_prop) (by fun_prop)]
  simp_rw [rowChar_point]
  rw [integral_fintype_prod_eq_prod (f:=fun j : Coordinates I => fun x : ℝ =>
    Complex.exp (((weights j.1 j.2.1*t j.1:ℝ):ℂ)*Complex.I*(x:ℂ)^2/2))]
  change (∏ j : Coordinates I, quadChar (weights j.1 j.2.1*t j.1)) = _
  simp only [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_two,← pow_two,quadChar_sq]

#print axioms quadChar_sq
#print axioms rowLaw_char
end
end C19
