module
public import RelativePairFrame
public import AllHolesPSDCollar

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 900000
variable {K I J:Type*}[Fintype K][Fintype I][Fintype J][DecidableEq K][DecidableEq I][DecidableEq J]

theorem eNorm_mulVec_bound(M:Matrix I K ℂ)(v:K→ℂ):
    eNorm (M*ᵥv)≤‖M‖*eNorm v:=by
  let B:Matrix K Unit ℂ:=Matrix.replicateCol Unit v
  have e:M*B=Matrix.replicateCol Unit (M*ᵥv):=by
    ext i j
    simp [B,Matrix.mul_apply,Matrix.mulVec,dotProduct]
  have h:=Matrix.frobenius_norm_mul M B
  rw [e,Matrix.frobenius_norm_replicateCol,show B=Matrix.replicateCol Unit v from rfl,
    Matrix.frobenius_norm_replicateCol] at h
  exact h

theorem eNorm_mulVec_contract(M:Matrix I K ℂ)(v:K→ℂ)(h:(1-Mᴴ*M).PosSemidef):
    eNorm (M*ᵥv)≤eNorm v:=by
  let B:Matrix K Unit ℂ:=Matrix.replicateCol Unit v
  have e:M*B=Matrix.replicateCol Unit (M*ᵥv):=by
    ext i j
    simp [B,Matrix.mul_apply,Matrix.mulVec,dotProduct]
  have hb:=frob_left_contract M B h
  rw [e,Matrix.frobenius_norm_replicateCol,show B=Matrix.replicateCol Unit v from rfl,
    Matrix.frobenius_norm_replicateCol] at hb
  exact hb

theorem matrix_form_frob_bound(E:Matrix K K ℂ)(v:K→ℂ):
    |(ses E v v).re|≤‖E‖*mass v:=by
  change |(linf v (E*ᵥv)).re|≤_
  calc
    _≤‖linf v (E*ᵥv)‖:=Complex.abs_re_le_norm _
    _≤eNorm v*eNorm (E*ᵥv):=linf_cauchy _ _
    _≤eNorm v*(‖E‖*eNorm v):=mul_le_mul_of_nonneg_left (eNorm_mulVec_bound _ _) (eNorm_nonneg _)
    _=_:=by rw [←eNorm_sq];ring
theorem mass_mulVec_bound(M:Matrix I K ℂ)(v:K→ℂ):
    mass (M*ᵥv)≤‖M‖^2*mass v:=by
  rw [←eNorm_sq (M*ᵥv),←eNorm_sq v,←mul_pow]
  exact (sq_le_sq₀ (eNorm_nonneg _) (mul_nonneg (norm_nonneg _) (eNorm_nonneg _))).mpr
    (eNorm_mulVec_bound M v)

theorem mulVec_mass_form(M:Matrix I K ℂ)(v:K→ℂ):
    mass (M*ᵥv)=(ses (Mᴴ*M) v v).re:=by
  rw [←Complex.ofReal_re (mass (M*ᵥv)),←linf_mass,linf_matrix_congruence]
  rfl
theorem mass_adjoint_form(M:Matrix I K ℂ)(v:I→ℂ):
    mass (Mᴴ*ᵥv)=(ses (M*Mᴴ) v v).re:=by rw [mulVec_mass_form,Matrix.conjTranspose_conjTranspose]

theorem linf_rect_adjoint(M:Matrix I K ℂ)(u:I→ℂ)(v:K→ℂ):
    linf (Mᴴ*ᵥu) v=linf u (M*ᵥv):=by
  unfold linf
  rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,←Matrix.dotProduct_mulVec]

theorem ses_sub_matrix(M N:Matrix K K ℂ)(u v:K→ℂ):
    ses (M-N) u v=ses M u v-ses N u v:=by
  simp [ses,Matrix.sub_mulVec,dotProduct_sub]
theorem ses_smul_matrix(M:Matrix K K ℂ)(c:ℝ)(u v:K→ℂ):
    (ses (c •M) u v).re=c*(ses M u v).re:=by
  simp [ses,Matrix.smul_mulVec,dotProduct_smul,Complex.smul_re]

theorem unit_hole_projection_mass(q v:K→ℂ)(hq:mass q=1):
    mass v=normSq (linf q v)+mass (holeProj q*ᵥv):=by
  have e:=ses_projector_mass (holeProj q) (holeProj_hermitian q) (holeProj_idem q hq) v
  have h:=congrArg Complex.re e
  rw [Complex.ofReal_re,holeProj,ses_sub_matrix,Complex.sub_re,dyad_real_form] at h
  have he:linf v q=conj (linf q v):=(linf_conj q v).symm
  rw [he,Complex.normSq_conj] at h
  have e1:ses 1 v v=linf v v:=by simp [ses,linf]
  rw [e1,linf_mass,Complex.ofReal_re] at h
  change mass v=normSq (linf q v)+mass ((1-dyad q q)*ᵥv)
  linarith only [h]

theorem frob_hole_projection_reduction(M:Matrix I K ℂ)(q:K→ℂ)(hq:mass q=1):
    ‖M*holeProj q‖^2=‖M‖^2-(ses (Mᴴ*M) q q).re:=by
  let P:=holeProj q
  have hp:P.IsHermitian:=holeProj_hermitian q
  have hi:P*P=P:=holeProj_idem q hq
  rw [frob_sq_trace (M*P),Matrix.conjTranspose_mul,hp.eq,frob_sq_trace M]
  have e:((P*Mᴴ)*(M*P)).trace=(Mᴴ*M*P).trace:=by
    calc
      _=(P*(Mᴴ*M)*P).trace:=by simp only [Matrix.mul_assoc]
      _=((Mᴴ*M)*P*P).trace:=by rw [Matrix.mul_assoc P (Mᴴ*M) P,Matrix.trace_mul_comm]
      _=_:=by rw [Matrix.mul_assoc,hi]
  rw [e]
  unfold P holeProj
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re,QubitCollar.trace_mul_d]

theorem projection_adjoint_contract(M:Matrix I K ℂ)(P:Matrix K K ℂ)
    (hp:P.IsHermitian)(hi:P*P=P)(hM:Mᴴ*M=P)(v:I→ℂ):
    eNorm (Mᴴ*ᵥv)≤eNorm v:=by
  have hzero:M*(1-P)=0:=by
    have eq:((M*(1-P))ᴴ*(M*(1-P)))=0:=by
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hp.eq]
      calc
        _=(1-P)*(Mᴴ*M)*(1-P):=by simp only [Matrix.mul_assoc]
        _=(1-P)*P*(1-P):=by rw [hM]
        _=0:=by rw [Matrix.sub_mul,Matrix.one_mul,hi,sub_self,Matrix.zero_mul]
    have h:‖M*(1-P)‖^2=0:=by rw [frob_sq_trace,eq,Matrix.trace_zero,Complex.zero_re]
    have hz:‖M*(1-P)‖=0:=by nlinarith
    exact norm_eq_zero.mp hz
  have fix:M*P=M:=by rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hzero;exact hzero.symm
  let S:=M*Mᴴ
  have hs:S.IsHermitian:=by unfold S Matrix.IsHermitian;simp
  have hsi:S*S=S:=by
    unfold S
    calc
      _=M*(Mᴴ*M)*Mᴴ:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [hM,fix]
  have comp:(1-S).PosSemidef:=by
    have he:(1-S)*(1-S)=1-S:=by
      calc
        _=1-S-S+S*S:=by noncomm_ring
        _=_:=by rw [hsi];abel
    have hh:(1-S).IsHermitian:=Matrix.isHermitian_one.sub hs
    have h:=Matrix.posSemidef_conjTranspose_mul_self (1-S)
    rwa [hh.eq,he] at h
  apply eNorm_mulVec_contract
  rw [Matrix.conjTranspose_conjTranspose]
  exact comp

theorem spectral_form_upper(H:Matrix K K ℂ)(hh:H.IsHermitian)(a:ℝ)
    (ha:∀i,hh.eigenvalues i≤a)(v:K→ℂ):
    (ses H v v).re≤a*mass v:=by
  let U:=hh.eigenvectorUnitary
  let f:=hh.eigenvalues
  have hspec:H=specM U f:=by
    simpa [specM,U,f,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hh.spectral_theorem
  have hP:(a •(1:Matrix K K ℂ)-H).PosSemidef:=by
    rw [hspec,←specM_one U,specM_real_scale,specM_sub]
    exact specM_psd_real U _ (fun i=>by simp;linarith [ha i])
  have h:= (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg v)).1
  change 0≤(ses (a •(1:Matrix K K ℂ)-H) v v).re at h
  rw [ses_sub_matrix,Complex.sub_re,ses_smul_matrix] at h
  have e:ses 1 v v=linf v v:=by simp [ses,linf]
  rw [e,linf_mass,Complex.ofReal_re] at h
  linarith

theorem phase_scalar(z:ℂ):∃c:ℂ,‖c‖=1∧(c*z).re=‖z‖:=by
  by_cases hz:z=0
  · exact ⟨1,by simp,by simp [hz]⟩
  · let c:=conj z/(‖z‖:ℂ)
    have hn:‖z‖≠0:=norm_ne_zero_iff.mpr hz
    have hc:‖c‖=1:=by simp [c,norm_div,hn,norm_conj,abs_of_nonneg (norm_nonneg _)]
    have h:c*z=(‖z‖:ℂ):=by
      unfold c
      rw [div_mul_eq_mul_div,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
      field_simp
    exact ⟨c,hc,by rw [h,Complex.ofReal_re]⟩

theorem sqrt_error_lower {x y e:ℝ}(hx:0≤x)(hy:0≤y)(he:0≤e)(h:y^2-e≤x^2):
    y-Real.sqrt e≤x:=by
  by_cases hxy:y≤x
  · linarith [Real.sqrt_nonneg e]
  · have hd:0≤y-x:=by linarith
    have hs:(y-x)^2≤e:=by nlinarith [mul_nonneg hx hd]
    have ht: y-x≤Real.sqrt e:=(sq_le_sq₀ hd (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt he])
    linarith

end
end SchmidtCollar
#print axioms SchmidtCollar.projection_adjoint_contract
#print axioms SchmidtCollar.spectral_form_upper
