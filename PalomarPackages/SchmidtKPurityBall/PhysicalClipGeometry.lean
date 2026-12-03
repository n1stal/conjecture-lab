module
public import MatrixVectorGeometry
public import ClipGeometry

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 900000
variable {K A B:Type*}[Fintype K][Fintype A][Fintype B][DecidableEq K][DecidableEq A][DecidableEq B]

theorem normalized_kBP_detector [Nonempty A][Nonempty B]{k:ℕ}(hk:2≤k)
    (X:Mat A B)(hx:X.IsHermitian)(hne:¬schmidtK k X):
    ∃H:Mat A B,H.IsHermitian∧kBP k H∧H.trace.re=1∧(H*X).trace.re<0:=by
  obtain ⟨H,hh,hb,hn⟩:=strict_kBP_separator (by omega:1≤k) hx hne
  obtain ⟨ht,hnorm⟩:=twoBP_trace_nonnegative H hh (kBP_two hk hb)
  have ht':0<H.trace.re:=by
    by_contra! no
    have e:H.trace.re=0:=le_antisymm no ht
    rw [e,zero_pow (by decide:2≠0),←frob_sq_eFrob] at hnorm
    have h0:‖H‖=0:=by nlinarith
    have hz:H=0:=norm_eq_zero.mp h0
    simp [hz] at hn
  let c:ℝ:=H.trace.re⁻¹
  have cp:0<c:=inv_pos.mpr ht'
  refine ⟨c •H,?_,kBP_scale H hb c cp.le,?_,?_⟩
  · rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,hh.eq]
    rfl
  · rw [Matrix.trace_smul,Complex.smul_re]
    exact inv_mul_cancel₀ ht'.ne'
  · rw [Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re]
    exact mul_neg_of_pos_of_neg cp hn

theorem canonical_spec (H:Matrix K K ℂ)(hh:H.IsHermitian):
    H=specM hh.eigenvectorUnitary hh.eigenvalues:=by
  simpa [specM,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hh.spectral_theorem

theorem scalar_kBP_radius {k:ℕ}(hk:2≤k)(hd:k<Fintype.card (A×B))
    (H:Mat A B)(hh:H.IsHermitian)(hb:kBP k H)(ht:H.trace.re=1)
    (y:A×B→ℝ)(hy:∀i,0≤y i)(hn:∑i,(y i-1)^2≤(k:ℝ)):
    0≤∑i,hh.eigenvalues i*y i:=by
  by_cases h:k=2
  · subst k
    exact spectral_radius_two hh.eigenvalues y (witness_spectral_condition H hh (kBP_two le_rfl hb) ht) hy (by simpa using hn)
  · exact gamma_spectral_radius k hh.eigenvalues y (by omega) hd
      (witness_gamma_condition H hh hb ht) hy hn

theorem unitary_adjoint_frob(U:unitary (Matrix K K ℂ))(X:Matrix K K ℂ):
    eFrob ((U:Matrix K K ℂ)ᴴ*X*(U:Matrix K K ℂ))=eFrob X:=by
  let M:Matrix K K ℂ:=U
  let V:unitary (Matrix K K ℂ):=⟨Mᴴ,⟨by change Mᴴᴴ*Mᴴ=1;rw [conjTranspose_conjTranspose];exact U.property.2,
    by change Mᴴ*Mᴴᴴ=1;rw [conjTranspose_conjTranspose];exact U.property.1⟩⟩
  have e:=unitary_frob V X
  change eFrob (Mᴴ*X*Mᴴᴴ)=eFrob X at e
  rwa [Matrix.conjTranspose_conjTranspose] at e

theorem unitary_spec_diagonal(U:unitary (Matrix K K ℂ))(f:K→ℝ):
    (U:Matrix K K ℂ)ᴴ*specM U f*(U:Matrix K K ℂ)=diagonal (fun i=>(f i:ℂ)):=by
  let M:Matrix K K ℂ:=U
  unfold specM
  change Mᴴ*(M*diagonal _*Mᴴ)*M=_
  calc
    _=(Mᴴ*M)*diagonal (fun i=>(f i:ℂ))*(Mᴴ*M):=by simp only [Matrix.mul_assoc]
    _=_:=by rw [show Mᴴ*M=1 from U.property.1,Matrix.one_mul,Matrix.mul_one]

theorem conjugate_distance(U:unitary (Matrix K K ℂ))(X:Matrix K K ℂ)(f:K→ℝ):
    eFrob ((U:Matrix K K ℂ)ᴴ*X*(U:Matrix K K ℂ)-diagonal (fun i=>(f i:ℂ)))=
      eFrob (X-specM U f):=by
  let M:Matrix K K ℂ:=U
  have eq:Mᴴ*X*M-diagonal (fun i=>(f i:ℂ))=Mᴴ*(X-specM U f)*M:=by
    rw [Matrix.mul_sub,Matrix.sub_mul,unitary_spec_diagonal U f]
  rw [eq,unitary_adjoint_frob U]

theorem hermitian_diag_real(Y:Matrix K K ℂ)(hy:Y.IsHermitian)(i:K):(Y i i).im=0:=by
  apply Complex.conj_eq_iff_im.mp
  exact hy.apply i i

theorem diag_real_norm_sq(Y:Matrix K K ℂ)(hy:Y.IsHermitian)(f:K→ℝ)(i:K):
    ‖(Y-diagonal (fun j=>(f j:ℂ))) i i‖^2=((Y i i).re-f i)^2:=by
  rw [←Complex.normSq_eq_norm_sq,Matrix.sub_apply,Matrix.diagonal_apply_eq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,hermitian_diag_real Y hy i]
  ring

theorem diagonal_distance_difference(Y:Matrix K K ℂ)(hy:Y.IsHermitian)(f g:K→ℝ):
    eFrob (Y-diagonal (fun i=>(f i:ℂ)))-eFrob (Y-diagonal (fun i=>(g i:ℂ)))=
      ∑i,(((Y i i).re-f i)^2-((Y i i).re-g i)^2):=by
  unfold eFrob
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_sub_distrib]
  rw [sum_eq_single i]
  · rw [diag_real_norm_sq Y hy f i,diag_real_norm_sq Y hy g i]
  · intro j hj hjne
    simp [Matrix.sub_apply,Matrix.diagonal_apply,Ne.symm hjne]
  · simp

/-- A negative detector near the radius-k boundary is physically close
to its exact clipped zero-pairing spectral point, including offdiagonals. -/
theorem detector_clip_distance {k:ℕ}(hk:2≤k)(hd:k<Fintype.card (A×B))
    (H X:Mat A B)(hh:H.IsHermitian)(hb:kBP k H)(ht:H.trace.re=1)
    (hx:X.PosSemidef)(hneg:(H*X).trace.re<0):
    ∃t:ℝ,0<t∧clipScore hh.eigenvalues t=0∧
      (k:ℝ)≤(∑i,(clip t (hh.eigenvalues i)-1)^2)∧
      (∑i,(clip t (hh.eigenvalues i)-1)^2)+
        eFrob (X-specM hh.eigenvectorUnitary (fun i=>clip t (hh.eigenvalues i)))≤eFrob (X-1)∧
      (∃i,hh.eigenvalues i<0):=by
  let U:=hh.eigenvectorUnitary
  let M:Mat A B:=U
  let l:=hh.eigenvalues
  let Y:=Mᴴ*X*M
  let y(i:A×B):ℝ:=(Y i i).re
  have hY:Y.PosSemidef:=hx.conjTranspose_mul_mul_same M
  have hy:∀i,0≤y i:=fun i=>(Complex.nonneg_iff.mp (hY.diag_nonneg (i:=i))).1
  have tr:∑i,l i=1:=by rw [←specM_trace U l,←canonical_spec H hh,ht]
  have score:∑i,l i*y i<0:=by
    rw [canonical_spec H hh,spec_trace_weights] at hneg
    exact hneg
  have hn:∃i,l i<0:=by
    by_contra! n
    exact (not_lt_of_ge (sum_nonneg (fun i _=>mul_nonneg (n i) (hy i)))) score
  obtain ⟨t,tp,ts⟩:=clipScore_has_root l tr hn
  let b(i:A×B):ℝ:=clip t (l i)
  have low:(k:ℝ)≤∑i,(b i-1)^2:=clip_distance_lower l t k tp.le ts hn
    (scalar_kBP_radius hk hd H hh hb ht)
  have py:=clip_negative_pythagorean l y t tp.le ts hy score.le
  have d1:eFrob (Y-1)=eFrob (X-1):=by
    have h:=conjugate_distance U X (fun _=>1)
    rw [specM_one U] at h
    simpa [Y,M,Complex.ofReal_one,Matrix.diagonal_one] using h
  have d2:eFrob (Y-diagonal (fun i=>(b i:ℂ)))=eFrob (X-specM U b):=
    conjugate_distance U X b
  have dd:=diagonal_distance_difference Y hY.isHermitian (fun _=>1) b
  simp only [Complex.ofReal_one,Matrix.diagonal_one] at dd
  rw [d1,d2,sum_sub_distrib] at dd
  change eFrob (X-1)-eFrob (X-specM U b)=
    (∑i,(y i-1)^2)-(∑i,(y i-b i)^2) at dd
  change (∑i,(b i-1)^2)+(∑i,(y i-b i)^2)≤∑i,(y i-1)^2 at py
  refine ⟨t,tp,ts,low,?_,hn⟩
  linarith only [dd,py]
end
end SchmidtCollar
#print axioms SchmidtCollar.normalized_kBP_detector
#print axioms SchmidtCollar.detector_clip_distance
