module
public import GaussianModel
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace

@[expose] public section
namespace C19
noncomputable section
open Matrix Finset Complex MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 600000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def unginibre (A : Matrix Qubit I ℂ) : Noise I :=
  WithLp.toLp 2 (fun (x : Coordinates I) =>
    Real.sqrt 2 * if x.2.2=0 then (A x.1 x.2.1).re else (A x.1 x.2.1).im)

theorem ginibre_re (g : Noise I) (a : Qubit) (i : I) :
    (ginibre g a i).re = g (a,i,0) / Real.sqrt 2 := by
  simp [ginibre,Complex.mul_re]

theorem ginibre_im (g : Noise I) (a : Qubit) (i : I) :
    (ginibre g a i).im = g (a,i,1) / Real.sqrt 2 := by
  simp [ginibre,Complex.mul_im]

theorem ginibre_unginibre (A : Matrix Qubit I ℂ) : ginibre (unginibre A) = A := by
  ext a i
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  apply Complex.ext
  · rw [ginibre_re]
    change (Real.sqrt 2*(A a i).re)/Real.sqrt 2 = _
    field_simp
  · rw [ginibre_im]
    change (Real.sqrt 2*(A a i).im)/Real.sqrt 2 = _
    field_simp

theorem unginibre_ginibre (g : Noise I) : unginibre (ginibre g) = g := by
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  ext ⟨a,i,k⟩
  fin_cases k <;> simp [unginibre,ginibre_re,ginibre_im] <;> field_simp

theorem ginibre_add (g h : Noise I) : ginibre (g+h) = ginibre g+ginibre h := by
  ext a i
  apply Complex.ext <;> simp [ginibre_re,ginibre_im,add_div]

theorem ginibre_smul (t : ℝ) (g : Noise I) : ginibre (t•g) = t•ginibre g := by
  ext a i
  apply Complex.ext <;> simp [ginibre_re,ginibre_im,Complex.real_smul,mul_div_assoc]

def ginibreEquiv (I : Type) [Fintype I] [DecidableEq I] : Noise I ≃ₗ[ℝ] Matrix Qubit I ℂ where
  toFun := ginibre
  invFun := unginibre
  left_inv := unginibre_ginibre
  right_inv := ginibre_unginibre
  map_add' := ginibre_add
  map_smul' := ginibre_smul

theorem unginibre_add (A B : Matrix Qubit I ℂ) :
    unginibre (A+B)=unginibre A+unginibre B :=
  (ginibreEquiv I).symm.map_add A B

theorem unginibre_smul (t : ℝ) (A : Matrix Qubit I ℂ) :
    unginibre (t•A)=t•unginibre A :=
  (ginibreEquiv I).symm.map_smul t A

theorem trace_energy (A : Matrix Qubit I ℂ) :
    (A*Aᴴ).trace.re = ∑ a : Qubit, ∑ i : I, Complex.normSq (A a i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  rw [show A a i * star (A a i) = (Complex.normSq (A a i):ℂ) from
    Complex.mul_conj (A a i)]
  simp

theorem unginibre_norm_sq (A : Matrix Qubit I ℂ) :
    ‖unginibre A‖^2 = 2 * (A*Aᴴ).trace.re := by
  rw [EuclideanSpace.real_norm_sq_eq,trace_energy]
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  change (∑ k : Fin 2, (Real.sqrt 2 * if k=0 then (A a i).re else (A a i).im)^2) =
    2*Complex.normSq (A a i)
  rw [Fin.sum_univ_two]
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  norm_num [Complex.normSq_apply,mul_pow,hs]
  ring

theorem ginibre_norm_sq (g : Noise I) :
    ‖g‖^2 = 2*(ginibre g*(ginibre g)ᴴ).trace.re := by
  simpa [unginibre_ginibre] using unginibre_norm_sq (ginibre g)

def rightLin (U : Matrix I J ℂ) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1) :
    Noise I ≃ₗ[ℝ] Noise J where
  toFun g := unginibre (ginibre g*U)
  invFun g := unginibre (ginibre g*Uᴴ)
  left_inv g := by
    simp [ginibre_unginibre,Matrix.mul_assoc,hr,unginibre_ginibre]
  right_inv g := by
    simp [ginibre_unginibre,Matrix.mul_assoc,hl,unginibre_ginibre]
  map_add' g h := by rw [ginibre_add,Matrix.add_mul,unginibre_add]
  map_smul' t g := by simp [ginibre_smul,Matrix.smul_mul,unginibre_smul]

def rightIso (U : Matrix I J ℂ) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1) :
    Noise I ≃ₗᵢ[ℝ] Noise J where
  toLinearEquiv := rightLin U hl hr
  norm_map' g := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖unginibre (ginibre g*U)‖^2=‖g‖^2
    rw [unginibre_norm_sq,ginibre_norm_sq,Matrix.conjTranspose_mul]
    have he : ginibre g*U*(Uᴴ*(ginibre g)ᴴ) = ginibre g*(ginibre g)ᴴ := by
      simp [Matrix.mul_assoc,← Matrix.mul_assoc U Uᴴ,hr]
    rw [he]

def leftLin (U : QOp) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1) : Noise I ≃ₗ[ℝ] Noise I where
  toFun g := unginibre (U*ginibre g)
  invFun g := unginibre (Uᴴ*ginibre g)
  left_inv g := by
    simp [ginibre_unginibre,← Matrix.mul_assoc,hl,unginibre_ginibre]
  right_inv g := by
    simp [ginibre_unginibre,← Matrix.mul_assoc,hr,unginibre_ginibre]
  map_add' g h := by rw [ginibre_add,Matrix.mul_add,unginibre_add]
  map_smul' t g := by simp [ginibre_smul,Matrix.mul_smul,unginibre_smul]

def leftIso (U : QOp) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1) : Noise I ≃ₗᵢ[ℝ] Noise I where
  toLinearEquiv := leftLin U hl hr
  norm_map' g := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖unginibre (U*ginibre g)‖^2=‖g‖^2
    rw [unginibre_norm_sq,ginibre_norm_sq,Matrix.conjTranspose_mul]
    have he : (U*ginibre g*(ginibre g)ᴴ*Uᴴ).trace=(ginibre g*(ginibre g)ᴴ).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc,hl,Matrix.one_mul]
    simp only [← Matrix.mul_assoc,he]

@[simp] theorem ginibre_rightIso (U : Matrix I J ℂ) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1) (g : Noise I) :
    ginibre (rightIso U hl hr g) = ginibre g*U := ginibre_unginibre _

@[simp] theorem ginibre_leftIso (U : QOp) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1) (g : Noise I) :
    ginibre (leftIso U hl hr g) = U*ginibre g := ginibre_unginibre _

theorem gaussian_right_map (U : Matrix I J ℂ) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1) :
    (gaussianLaw I).map (rightIso U hl hr) = gaussianLaw J :=
  ProbabilityTheory.stdGaussian_map _

theorem gaussian_left_map (U : QOp) (hl : Uᴴ*U=1) (hr : U*Uᴴ=1) :
    (gaussianLaw I).map (leftIso (I:=I) U hl hr) = gaussianLaw I :=
  ProbabilityTheory.stdGaussian_map _

#print axioms gaussian_right_map
#print axioms gaussian_left_map
end
end C19
