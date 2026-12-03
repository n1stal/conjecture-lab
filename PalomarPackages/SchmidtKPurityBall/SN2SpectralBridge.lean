module
public import SN2SpectralReal
public import SN2Frame
public import QubitUnitaryMetric

@[expose] public section
open Matrix Finset Complex PPTBoundary QubitCollar
open scoped ComplexOrder ComplexConjugate BigOperators
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {K A B:Type*}[Fintype K][Fintype A][Fintype B][DecidableEq K][DecidableEq A][DecidableEq B]

/-- Real spectral data in actual complex Hermitian matrix coordinates. -/
def specM (U:unitary (Matrix K K ℂ))(f:K→ℝ):Matrix K K ℂ:=
  (U:Matrix K K ℂ)*diagonal (fun i=>(f i:ℂ))*(U:Matrix K K ℂ)ᴴ
theorem specM_herm (U:unitary (Matrix K K ℂ))(f:K→ℝ):(specM U f).IsHermitian:=by
  apply Matrix.isHermitian_mul_mul_conjTranspose
  ext i j
  by_cases e:i=j
  · subst j; simp [conjTranspose_apply,diagonal_apply]
  · simp [conjTranspose_apply,diagonal_apply,e,Ne.symm e]
theorem specM_trace (U:unitary (Matrix K K ℂ))(f:K→ℝ):(specM U f).trace.re=∑i,f i:=by
  have uu:(U:Matrix K K ℂ)ᴴ*(U:Matrix K K ℂ)=1:=U.property.1
  unfold specM
  rw [trace_mul_cycle,uu,Matrix.one_mul,trace_diagonal,Complex.re_sum]
  simp
theorem specM_mul (U:unitary (Matrix K K ℂ))(f g:K→ℝ):
    specM U f*specM U g=specM U (fun i=>f i*g i):=by
  let M:Matrix K K ℂ:=U
  have uu:Mᴴ*M=1:=U.property.1
  unfold specM
  change (M*diagonal (fun i=>(f i:ℂ))*Mᴴ)*(M*diagonal (fun i=>(g i:ℂ))*Mᴴ)=_
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc Mᴴ M,uu,Matrix.one_mul,←Matrix.mul_assoc (diagonal (fun i=>(f i:ℂ))),
    diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]
  rfl
theorem specM_one (U:unitary (Matrix K K ℂ)):specM U (fun _=>1)=1:=by
  unfold specM
  simp only [Complex.ofReal_one]
  rw [Matrix.diagonal_one,Matrix.mul_one]
  exact U.property.2
theorem specM_sub (U:unitary (Matrix K K ℂ))(f g:K→ℝ):
    specM U f-specM U g=specM U (fun i=>f i-g i):=by
  unfold specM
  rw [←Matrix.sub_mul,←Matrix.mul_sub]
  congr 1
  congr 1
  ext i j;by_cases e:i=j<;>simp [Matrix.diagonal_apply,e,Complex.ofReal_sub]
theorem specM_frob (U:unitary (Matrix K K ℂ))(f:K→ℝ):eFrob (specM U f)=∑i,(f i)^2:=by
  rw [eFrob,←hsNormSq_sum,(specM_herm U f).eq,specM_mul,specM_trace]
  simp [pow_two]
theorem specM_dev (U:unitary (Matrix K K ℂ))(f:K→ℝ):eFrob (specM U f-1)=∑i,(f i-1)^2:=by
  rw [←specM_one U,specM_sub,specM_frob]

/-- The exact spectral condition on every radius-one perturbation follows
from physical two-block positivity plus Gurvits--Barnum, not as an axiom. -/
theorem witness_spectral_condition (H:Matrix (A×B) (A×B) ℂ)(hh:H.IsHermitian)(hb:twoBP H)
    (ht:H.trace.re=1):spectralCondition hh.eigenvalues:=by
  let U:=hh.eigenvectorUnitary
  let l:=hh.eigenvalues
  have spec:H=specM U l:=by
    simpa [specM,U,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hh.spectral_theorem
  have tr:(∑i,l i)=1:=by rw [←specM_trace U l,←spec,ht]
  refine ⟨tr,?_⟩
  intro f hf
  have bs:Separable (specM U f):=arbitrary_unit_ball (specM_herm _ _) (by rwa [specM_dev])
  have hb':twoBP (specM U l):=by rw [←spec];exact hb
  have b:=product_frame_bound (specM U l) (specM U f) (specM_herm U l) hb' bs
  simp only [specM_mul,specM_trace,pow_two] at b ⊢
  simpa only [mul_assoc,l] using b

theorem normalized_twoBP_nonnegative (H X:Matrix (A×B) (A×B) ℂ)(hh:H.IsHermitian)(hb:twoBP H)
    (ht:H.trace.re=1)(hx:X.PosSemidef)(hf:eFrob (X-1)≤2):
    0≤(H*X).trace.re:=by
  let U:=hh.eigenvectorUnitary
  let M:Matrix (A×B) (A×B) ℂ:=U
  let l:=hh.eigenvalues
  let Y:=Mᴴ*X*M
  let y (i:A×B):ℝ:=(Y i i).re
  have spec:H=specM U l:=by
    simpa [specM,U,l,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hh.spectral_theorem
  have u1:Mᴴ*M=1:=U.property.1
  have u2:M*Mᴴ=1:=U.property.2
  have py:Y.PosSemidef:=hx.conjTranspose_mul_mul_same M
  have yp:∀i,0≤y i:=fun i=>(Complex.nonneg_iff.mp (py.diag_nonneg (i:=i))).1
  have fy:eFrob (Y-1)=eFrob (X-1):=by
    have eq:Y-1=Mᴴ*(X-1)*M:=by unfold Y;rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,u1]
    rw [eq]
    let V:unitary (Matrix (A×B) (A×B) ℂ):=⟨Mᴴ,⟨by change Mᴴᴴ*Mᴴ=1;rw [conjTranspose_conjTranspose,u2],
      by change Mᴴ*Mᴴᴴ=1;rw [conjTranspose_conjTranspose,u1]⟩⟩
    have e:=unitary_frob V (X-1)
    change eFrob (Mᴴ*(X-1)*Mᴴᴴ)=eFrob (X-1) at e
    rwa [conjTranspose_conjTranspose] at e
  have normY:(∑i,(y i-1)^2)≤2:=by
    apply le_trans _ (fy.trans_le hf)
    unfold eFrob
    apply sum_le_sum;intro i _
    apply le_trans _ (single_le_sum (f:=fun j=>‖(Y-1) i j‖^2) (fun _ _=>sq_nonneg _) (mem_univ i))
    have g:((Y-1) i i).re=y i-1:=by simp [y,Matrix.one_apply]
    have e:=Complex.sq_norm_sub_sq_re ((Y-1) i i)
    rw [g] at e
    linarith [sq_nonneg ((Y-1) i i).im]
  have b:=spectral_radius_two l y (witness_spectral_condition H hh hb ht) yp normY
  have tr:(H*X).trace.re=∑i,l i*y i:=by
    rw [spec]
    change (M*diagonal (fun i=>(l i:ℂ))*Mᴴ*X).trace.re=_
    have e:(M*diagonal (fun i=>(l i:ℂ))*Mᴴ*X).trace=(diagonal (fun i=>(l i:ℂ))*Y).trace:=by
      simp only [Matrix.mul_assoc,Y]
      rw [Matrix.trace_mul_comm M]
      simp only [Matrix.mul_assoc]
    rw [e,Matrix.trace,Complex.re_sum]
    apply sum_congr rfl;intro i _
    simp [Matrix.diag,Matrix.diagonal_mul,y,Complex.mul_re]
  rw [tr]
  exact b

theorem twoBP_scale (H:Matrix (A×B) (A×B) ℂ)(hb:twoBP H)(c:ℝ)(hc:0≤c):
    twoBP (c •H):=by
  intro z hz
  have h:=hb z hz
  change 0≤(star z ⬝ᵥ((c •H)*ᵥz)).re
  rw [Matrix.smul_mulVec,dotProduct_smul,Complex.smul_re]
  exact mul_nonneg hc h

theorem twoBP_trace_nonnegative (H:Matrix (A×B) (A×B) ℂ)(hh:H.IsHermitian)(hb:twoBP H):
    0≤H.trace.re ∧ eFrob H≤H.trace.re^2:=by
  have s:Separable (1:Matrix (A×B) (A×B) ℂ):=arbitrary_unit_ball Matrix.isHermitian_one (by simp [eFrob])
  have h:=product_frame_bound H 1 hh hb s
  simp only [Matrix.mul_one] at h
  rw [eFrob,←hsNormSq_sum,hh.eq]
  exact h

/-- Physical dual positivity for every two-block-positive test, arbitrary
dimensions and actual positive semidefinite matrices. -/
theorem twoBP_ball_nonnegative (H X:Matrix (A×B) (A×B) ℂ)(hh:H.IsHermitian)(hb:twoBP H)
    (hx:X.PosSemidef)(hf:eFrob (X-1)≤2):0≤(H*X).trace.re:=by
  obtain ⟨ht,hs⟩:=twoBP_trace_nonnegative H hh hb
  by_cases hz:H.trace.re=0
  · rw [hz,zero_pow (by decide:2≠0)] at hs
    have he:H=0:=by
      ext i j
      have e:‖H i j‖^2≤eFrob H:=(single_le_sum (s:=univ) (fun j _=>sq_nonneg ‖H i j‖) (mem_univ j)).trans
        (single_le_sum (s:=univ) (fun k _=>sum_nonneg fun l _=>sq_nonneg ‖H k l‖) (mem_univ i))
      have n:‖H i j‖=0:=by nlinarith only [e,hs,norm_nonneg (H i j)]
      exact norm_eq_zero.mp n
    simp [he]
  let c:=H.trace.re⁻¹
  have cp:0<c:=inv_pos.mpr (lt_of_le_of_ne ht (Ne.symm hz))
  have hc:(c •H).IsHermitian:=by rw [Matrix.IsHermitian,conjTranspose_smul,hh.eq];rfl
  have ht1:(c •H).trace.re=1:=by rw [trace_smul,Complex.smul_re];exact inv_mul_cancel₀ hz
  have h:=normalized_twoBP_nonnegative (c •H) X hc (twoBP_scale H hb c cp.le) ht1 hx hf
  rw [Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re] at h
  change 0≤c*(H*X).trace.re at h
  exact nonneg_of_mul_nonneg_right h cp
#print axioms witness_spectral_condition
#print axioms twoBP_ball_nonnegative
end
end SchmidtTwo
