module
public import VolumeNorms
@[expose] public section
open Finset Matrix Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 900000
variable {J:Type*}[Fintype J][DecidableEq J]

theorem scalar_diag(r:ℝ):algebraMap ℝ (Matrix J J ℂ) r=diagonal (fun _=>(r:ℂ)):=by
  ext i j
  rw [Algebra.algebraMap_eq_smul_one]
  by_cases e:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,e]

theorem scalar_order_mono {r t:ℝ}(h:r≤t):
    algebraMap ℝ (Matrix J J ℂ) r≤algebraMap ℝ (Matrix J J ℂ) t:=by
  apply Matrix.le_iff.mpr
  rw [←map_sub,scalar_diag,Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.nonneg_iff.mpr ⟨by simpa using sub_nonneg.mpr h,by simp⟩

theorem herm_norm_eq (H:Matrix J J ℂ)(hH:H.IsHermitian):
    ‖H‖=‖fun i=> (hH.eigenvalues i:ℂ)‖:=by
  conv_lhs => rw [hH.spectral_theorem,Unitary.conjStarAlgAut_apply,←Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]
  rfl

theorem eigen_abs_le_norm (H:Matrix J J ℂ)(hH:H.IsHermitian)(i:J):|hH.eigenvalues i|≤‖H‖:=by
  have hh:‖(fun i=>(hH.eigenvalues i:ℂ))‖≤‖H‖:=le_of_eq (herm_norm_eq H hH).symm
  simpa using (pi_norm_le_iff_of_nonneg (norm_nonneg H)).mp hh i

theorem herm_le_scalar_of_norm {H:Matrix J J ℂ}(hH:H.IsHermitian){r:ℝ}(h:‖H‖≤r):
    H≤algebraMap ℝ (Matrix J J ℂ) r:=by
  let U:Matrix J J ℂ:=hH.eigenvectorUnitary
  let l:=hH.eigenvalues
  have u1:Uᴴ*U=1:=hH.eigenvectorUnitary.property.1
  have u2:U*Uᴴ=1:=hH.eigenvectorUnitary.property.2
  have spec:H=U*diagonal (fun i=>(l i:ℂ))*Uᴴ:=by
    simpa [U,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hH.spectral_theorem
  have e:algebraMap ℝ (Matrix J J ℂ) r-H=U*diagonal (fun i=>((r-l i:ℝ):ℂ))*Uᴴ:=by
    rw [spec,Algebra.algebraMap_eq_smul_one]
    have dd:diagonal (fun i=>((r-l i:ℝ):ℂ))=r • (1:Matrix J J ℂ)-diagonal (fun i=>(l i:ℂ)):=by
      ext i j
      by_cases e:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,e]
    rw [dd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,u2]
  apply Matrix.le_iff.mpr
  rw [e]
  have pd:(diagonal (fun i=>((r-l i:ℝ):ℂ)):Matrix J J ℂ).PosSemidef:=by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.nonneg_iff.mpr ⟨by
      change 0≤r-l i
      exact sub_nonneg.mpr ((le_abs_self (l i)).trans ((eigen_abs_le_norm H hH i).trans h)),by simp⟩
  exact pd.mul_mul_conjTranspose_same U

theorem psd_norm_le_of_le_scalar {H:Matrix J J ℂ}(hH:H.PosSemidef){r:ℝ}(r0:0≤r)
    (h:H≤algebraMap ℝ (Matrix J J ℂ) r):‖H‖≤r:=by
  let U:Matrix J J ℂ:=hH.isHermitian.eigenvectorUnitary
  let l:=hH.isHermitian.eigenvalues
  have u1:Uᴴ*U=1:=hH.isHermitian.eigenvectorUnitary.property.1
  have u2:U*Uᴴ=1:=hH.isHermitian.eigenvectorUnitary.property.2
  have spec:H=U*diagonal (fun i=>(l i:ℂ))*Uᴴ:=by
    simpa [U,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hH.isHermitian.spectral_theorem
  have hh: (algebraMap ℝ (Matrix J J ℂ) r-H).PosSemidef:=Matrix.le_iff.mp h
  have p: (Uᴴ*(algebraMap ℝ (Matrix J J ℂ) r-H)*U).PosSemidef:=hh.conjTranspose_mul_mul_same U
  have dd:Uᴴ*(algebraMap ℝ (Matrix J J ℂ) r-H)*U=
      diagonal (fun i=>((r-l i:ℝ):ℂ)):=by
    rw [spec,Algebra.algebraMap_eq_smul_one,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,u1]
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc Uᴴ U,u1,Matrix.one_mul,Matrix.mul_one]
    ext i j
    by_cases e:i=j <;> simp [Matrix.one_apply,Matrix.diagonal_apply,e]
  rw [dd,Matrix.posSemidef_diagonal_iff] at p
  rw [herm_norm_eq H hH.isHermitian]
  apply (pi_norm_le_iff_of_nonneg r0).mpr
  intro i
  rw [Complex.norm_real,Real.norm_of_nonneg (hH.eigenvalues_nonneg i)]
  have hi:0≤r-l i:=(Complex.nonneg_iff.mp (p i)).1
  linarith

#print axioms herm_le_scalar_of_norm
#print axioms psd_norm_le_of_le_scalar
end
end AbsoluteVolume
