module
public import QubitStrictGap

@[expose] public section
open Complex Matrix Finset PPTBoundary
open scoped ComplexConjugate ComplexOrder BigOperators
namespace QubitCollar
noncomputable section
variable {K:Type*} [Fintype K] [DecidableEq K]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
def eFrob (X:Matrix K K ℂ):ℝ:=∑i,∑j,‖X i j‖^2
theorem frob_id_eigen (X:Matrix K K ℂ) (hX:X.IsHermitian):
    eFrob (X-1)=∑i,(hX.eigenvalues i-1)^2:=by
  let U:Matrix K K ℂ:=hX.eigenvectorUnitary
  let d (i:K):ℂ:=(hX.eigenvalues i:ℂ)-1
  have hUU:U*Uᴴ=1:=hX.eigenvectorUnitary.property.2
  have hU:Uᴴ*U=1:=hX.eigenvectorUnitary.property.1
  have spec:X=U*diagonal (fun i=>(hX.eigenvalues i:ℂ))*Uᴴ:=by
    simpa [U,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Function.comp_def] using hX.spectral_theorem
  have diag:diagonal d=diagonal (fun i=>(hX.eigenvalues i:ℂ))-(1:Matrix K K ℂ):=by
    ext i j;by_cases h:i=j <;> simp [Matrix.diagonal_apply,one_apply,h,d]
  have hs:X-1=U*diagonal d*Uᴴ:=by rw [diag,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hUU,←spec]
  have tr:(X-1)ᴴ=X-1:=(hX.sub Matrix.isHermitian_one).eq
  rw [eFrob,←hsNormSq_sum,tr,hs]
  have simp':(U * diagonal d * Uᴴ) * (U * diagonal d * Uᴴ)=U*(diagonal d*diagonal d)*Uᴴ:=by
    rw [Matrix.mul_assoc U (diagonal d) Uᴴ,Matrix.mul_assoc U (diagonal d*Uᴴ)]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc Uᴴ U (diagonal d*Uᴴ),hU,Matrix.one_mul]
  rw [simp',trace_mul_cycle,hU,Matrix.one_mul,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum]
  apply sum_congr rfl;intro i _
  simp [d,Complex.mul_re]
  ring

theorem hermitian_psd_of_frob_unit {X:Matrix K K ℂ} (hX:X.IsHermitian) (h:eFrob (X-1)≤1) :X.PosSemidef:=by
  rw [frob_id_eigen _ hX] at h
  rw [hX.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have le: (hX.eigenvalues i-1)^2≤1:=
    (single_le_sum (s:=univ) (fun j _=>sq_nonneg (hX.eigenvalues j-1)) (mem_univ i)).trans h
  change 0≤hX.eigenvalues i
  nlinarith [sq_nonneg (hX.eigenvalues i)]

/-- The radius-one unnormalized physical ball requires only Hermiticity;
positivity is derived from Frobenius distance, not postulated for a difference of PSD operators. -/
theorem separable_hermitian_unit_ball {m n:ℕ} {X:Matrix (Fin m×Fin n) (Fin m×Fin n) ℂ}
   (hX:X.IsHermitian) (hn:eFrob (X-1)≤1):Separable X:=by
  apply mixedProducts_imp_separable
  apply D5.S3.Quantum.Entanglement.AbsoluteSeparability.GurvitsBarnumBall.separableCone_of_frob_ball X
    (hermitian_psd_of_frob_unit hX hn) 1 zero_le_one
  simpa [eFrob] using hn

/-- If the squared deviation from identity is strictly below 9/8, there are not
two independent eigen-directions with eigenvalues below 1/4, with multiplicity. -/
theorem atMostOneSmall (X:Matrix K K ℂ) (hX:X.IsHermitian) (hf:eFrob (X-1)<9/8)
    (i j:K) (hi:hX.eigenvalues i<1/4) (hj:hX.eigenvalues j<1/4):i=j:=by
  rw [frob_id_eigen X hX] at hf
  by_contra ne
  have cmp:∑w∈({i,j}:Finset K),(hX.eigenvalues w-1)^2≤∑w,(hX.eigenvalues w-1)^2:=
    sum_le_univ_sum_of_nonneg (fun q=>sq_nonneg (hX.eigenvalues q-1))
  simp [ne] at cmp
  have h₁:(3/4:ℝ)^2<(hX.eigenvalues i-1)^2:=by nlinarith [sq_nonneg (hX.eigenvalues i-1/4)]
  have h₂:(3/4:ℝ)^2<(hX.eigenvalues j-1)^2:=by nlinarith [sq_nonneg (hX.eigenvalues j-1/4)]
  linarith
#print axioms separable_hermitian_unit_ball
#print axioms atMostOneSmall
end
end QubitCollar
