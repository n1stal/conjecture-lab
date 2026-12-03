module
public import CofactorPhysical

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1200000
variable {K J Ω:Type*}[Fintype K][DecidableEq K][Fintype J][DecidableEq J][Fintype Ω][Nonempty Ω]

theorem rectangular_map_dyad (L:Matrix J K ℂ)(a:K→ℂ):
    dyad (L*ᵥa) (L*ᵥa)=L*dyad a a*Lᴴ:=by
  simp [dyad,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,star_mulVec]

theorem covariance_linear_push (L:Matrix J K ℂ)(z:Ω→K→ℂ):
    covariance (fun x=>L*ᵥz x)=L*covariance z*Lᴴ:=by
  rw [covariance_eq_sum,covariance_eq_sum]
  simp only [rectangular_map_dyad,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]

theorem covariance_ses (z:Ω→K→ℂ)(h:K→ℂ):
    ses (covariance z) h h=𝔼 x,linf h (z x)*conj (linf h (z x)):=by
  rw [←QubitCollar.trace_mul_d,Matrix.trace_mul_comm,covariance_mean_trace]
  simp only [PPTBoundary.ses_dyad]
  apply expect_congr rfl
  intro x _
  ring

theorem specM_det (U:unitary (Matrix K K ℂ))(f:K→ℝ):
    (SchmidtTwo.specM U f).det=∏i,(f i:ℂ):=by
  unfold SchmidtTwo.specM
  simp only [Matrix.det_mul,Matrix.det_diagonal]
  have uu:(U:Matrix K K ℂ)*(U:Matrix K K ℂ)ᴴ=1:=U.property.2
  have h:((U:Matrix K K ℂ).det)*((U:Matrix K K ℂ)ᴴ.det)=1:=by
    rw [←Matrix.det_mul,uu,Matrix.det_one]
  rw [mul_comm ((U:Matrix K K ℂ).det),mul_assoc,h,mul_one]

theorem specM_add (U:unitary (Matrix K K ℂ))(f g:K→ℝ):
    SchmidtTwo.specM U (fun i=>f i+g i)=SchmidtTwo.specM U f+SchmidtTwo.specM U g:=by
  unfold SchmidtTwo.specM
  have e:diagonal (fun i=>((f i+g i:ℝ):ℂ))=
      diagonal (fun i=>(f i:ℂ))+diagonal (fun i=>(g i:ℂ)):=by
    ext i j;by_cases h:i=j <;> simp [Matrix.diagonal_apply,h]
  rw [e,Matrix.mul_add,Matrix.add_mul]

theorem specM_const (U:unitary (Matrix K K ℂ))(b:ℝ):
    SchmidtTwo.specM U (fun _=>b)=b •(1:Matrix K K ℂ):=by
  unfold SchmidtTwo.specM
  have d:diagonal (fun _:K=>(b:ℂ))=b •(1:Matrix K K ℂ):=by
    ext i j;by_cases e:i=j <;> simp [Matrix.diagonal_apply,e,Matrix.one_apply,Complex.real_smul]
  have uu:(U:Matrix K K ℂ)*(U:Matrix K K ℂ)ᴴ=1:=U.property.2
  rw [d,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,uu]

/-- Determinant monotonicity against a scalar identity lower bound.
This is enough for the cofactor covariance bound, avoiding inverse
Schur complements and covering singular covariances exactly. -/
theorem det_ge_scalar (G:Matrix K K ℂ)(b:ℝ)(hb:0≤b)
    (h:(G-b •(1:Matrix K K ℂ)).PosSemidef):
    b^(Fintype.card K)≤G.det.re:=by
  let Y:=G-b •(1:Matrix K K ℂ)
  have yPSD:Y.PosSemidef:=h
  let U:=yPSD.isHermitian.eigenvectorUnitary
  let f:=yPSD.isHermitian.eigenvalues
  have eqY:Y=SchmidtTwo.specM U f:=by
    simpa [SchmidtTwo.specM,U,f,Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,Function.comp_def] using yPSD.isHermitian.spectral_theorem
  have eqG:G=SchmidtTwo.specM U (fun i=>f i+b):=by
    rw [specM_add,specM_const,←eqY]
    unfold Y
    abel
  rw [eqG,specM_det,←Complex.ofReal_prod,Complex.ofReal_re]
  have e:(∏i:K,b)=b^(Fintype.card K):=by simp
  rw [←e]
  apply Finset.prod_le_prod₀
  · intro i _;exact hb
  · intro i _
    exact le_add_of_nonneg_left (yPSD.eigenvalues_nonneg i)

def augRows {r:ℕ}(L:Matrix (Fin r) K ℂ)(h:K→ℂ):Matrix (Fin (r+1)) K ℂ:=
  fun a i=>(Fin.cons (conj (h i)) (fun j=>L j i):Fin (r+1)→ℂ) a

theorem augRows_mulVec {r:ℕ}(L:Matrix (Fin r) K ℂ)(h v:K→ℂ):
    augRows L h*ᵥv=Fin.cons (linf h v) (L*ᵥv):=by
  funext a
  refine Fin.cases ?_ (fun j=>?_) a
  · simp [augRows,linf,Matrix.mulVec,dotProduct,Pi.star_apply,Complex.star_def]
  · simp [augRows,Matrix.mulVec,dotProduct]

def cofactorSamples {r:ℕ}(L:Matrix (Fin r) K ℂ)(z:Ω→K→ℂ)(x:Fin (r+1)→Ω):K→ℂ:=
  cofactorVec L (fun j=>z (x j))

theorem cofactor_augMatrix {r:ℕ}(L:Matrix (Fin r) K ℂ)(h:K→ℂ)
    (z:Ω→K→ℂ)(x:Fin (r+1)→Ω):
    sampleMatrix (fun y=>augRows L h*ᵥz y) x=augForm L h (fun j=>z (x j)):=by
  ext i j
  simp only [sampleMatrix,augRows_mulVec,augForm]

/-- Exact cofactor covariance quadratic form via the determinant
of the augmented physical row compression. -/
theorem cofactor_covariance_form {r:ℕ}(L:Matrix (Fin r) K ℂ)(h:K→ℂ)(z:Ω→K→ℂ):
    ses (covariance (cofactorSamples L z)) h h=
      ((r+1).factorial:ℂ)*(augRows L h*covariance z*(augRows L h)ᴴ).det:=by
  rw [covariance_ses]
  simp only [cofactorSamples,linf_cofactor_det,←cofactor_augMatrix]
  rw [determinant_covariance_expect,covariance_linear_push,Fintype.card_fin]

#print axioms covariance_linear_push
#print axioms det_ge_scalar
#print axioms cofactor_covariance_form
end
end SchmidtCollar
