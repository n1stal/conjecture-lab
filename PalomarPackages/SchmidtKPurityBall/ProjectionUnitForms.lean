module
public import FiniteHoleWitness

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1000000
variable {K:Type*}[Fintype K][DecidableEq K]

theorem linf_hermitian_adj (P:Matrix K K ℂ)(hp:P.IsHermitian)(u v:K→ℂ):
    linf (P*ᵥu) v=linf u (P*ᵥv):=by
  simp [linf,Matrix.star_mulVec,Matrix.dotProduct_mulVec,hp.eq]

theorem ses_projector_mass (P:Matrix K K ℂ)(hp:P.IsHermitian)(hi:P*P=P)(x:K→ℂ):
    ses P x x=(mass (P*ᵥx):ℂ):=by
  rw [←linf_mass,linf_hermitian_adj P hp,Matrix.mulVec_mulVec,hi]
  rfl

theorem ses_supported_projector (P H:Matrix K K ℂ)(hp:P.IsHermitian)
    (hl:P*H=H)(hr:H*P=H)(x:K→ℂ):
    ses H (P*ᵥx) (P*ᵥx)=ses H x x:=by
  unfold ses
  rw [Matrix.star_mulVec,←Matrix.dotProduct_mulVec,hp.eq,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hl,hr]

theorem supported_unit_normalize (P:Matrix K K ℂ)(hi:P*P=P)(x:K→ℂ)
    (hx:P*ᵥx=x)(hn:x≠0):
    ∃u:K→ℂ,∃a:ℝ,0<a ∧ x=(a:ℂ) •u ∧ mass u=1 ∧ P*ᵥu=u:=by
  obtain ⟨u,a,he,hh⟩:=normalized_or_zero x
  rcases hh with h|h
  · have hm:mass u=1:=by
      have e:=h.2
      rw [linf_mass] at e
      exact_mod_cast e
    have fix:P*ᵥu=u:=by
      rw [he,Matrix.mulVec_smul] at hx
      funext i
      have e:=congrFun hx i
      simp only [Pi.smul_apply,smul_eq_mul] at e
      exact mul_left_cancel₀ (by exact_mod_cast h.1.ne') e
    exact ⟨u,a,h.1,he,hm,fix⟩
  · exact False.elim (hn (by simp [he,h.1]))

theorem ses_matrix_sub_smul (H P:Matrix K K ℂ)(c:ℝ)(x:K→ℂ):
    ses (H-c •P) x x=ses H x x-(c:ℂ)*ses P x x:=by
  simp [ses,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
    Complex.real_smul,smul_eq_mul]

theorem projector_unit_form_lower (H P:Matrix K K ℂ)(hh:H.IsHermitian)
    (hp:P.IsHermitian)(hi:P*P=P)(hl:P*H=H)(hr:H*P=H)(c:ℝ)
    (hu:∀u:K→ℂ,mass u=1→P*ᵥu=u→c≤(ses H u u).re):
    (H-c •P).PosSemidef:=by
  have he:(H-c •P).IsHermitian:=by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,hh.eq,hp.eq]
    rfl
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨he,?_⟩
  intro x
  change 0≤ses (H-c •P) x x
  apply Complex.nonneg_iff.mpr
  refine ⟨?_,(SchmidtTwo.ses_diag_im he x).symm⟩
  rw [ses_matrix_sub_smul,ses_projector_mass P hp hi,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  let w:=P*ᵥx
  rw [←ses_supported_projector P H hp hl hr x]
  change 0≤(ses H w w).re-c*mass w
  by_cases hw:w=0
  · simp [hw,ses,mass]
  have fix:P*ᵥw=w:=by unfold w;rw [Matrix.mulVec_mulVec,hi]
  obtain ⟨u,a,ha,hw',hm,hfix⟩:=supported_unit_normalize P hi w fix hw
  have e:mass w=a^2:=by
    rw [hw',←Complex.ofReal_inj,←linf_mass,linf_smul_left,linf_smul,linf_mass,hm,
      Complex.ofReal_one,Complex.conj_ofReal]
    push_cast
    ring
  rw [e,hw',ses_smull,ses_smulr,Complex.conj_ofReal,Complex.mul_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [zero_mul,sub_zero]
  nlinarith only [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr (hu u hm hfix))]

theorem projector_unit_form_equal (H P:Matrix K K ℂ)(hh:H.IsHermitian)
    (hp:P.IsHermitian)(hi:P*P=P)(hl:P*H=H)(hr:H*P=H)(c:ℝ)
    (hu:∀u:K→ℂ,mass u=1→P*ᵥu=u→(ses H u u).re=c):
    H=c •P:=by
  have lo:=projector_unit_form_lower H P hh hp hi hl hr c (fun u h1 h2=>(hu u h1 h2).ge)
  have hn:(-H).IsHermitian:=by rw [Matrix.IsHermitian,Matrix.conjTranspose_neg,hh.eq]
  have h1:P*(-H)=-H:=by rw [Matrix.mul_neg,hl]
  have h2:(-H)*P=-H:=by rw [Matrix.neg_mul,hr]
  have up:=projector_unit_form_lower (-H) P hn hp hi h1 h2 (-c) (fun u hu' hf=>by
    have e:=hu u hu' hf
    unfold ses at e
    simp [ses,Matrix.neg_mulVec,dotProduct_neg,e])
  have eq:-H-(-c) •P=c •P-H:=by simp only [neg_smul,sub_neg_eq_add];abel
  rw [eq] at up
  exact le_antisymm up lo

/-- Orthogonal complement of a unit hole q and r further orthonormal
rows L lying in that hole's complement. -/
def cofactorProj {r:ℕ}(q:K→ℂ)(L:Matrix (Fin r) K ℂ):Matrix K K ℂ:=
  holeProj q-Lᴴ*L

theorem cofactorProj_herm {r:ℕ}(q:K→ℂ)(L:Matrix (Fin r) K ℂ):
    (cofactorProj q L).IsHermitian:=by
  rw [Matrix.IsHermitian,cofactorProj,Matrix.conjTranspose_sub,
    (holeProj_hermitian q).eq,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem adjoint_hole_rows {r:ℕ}(q:K→ℂ)(L:Matrix (Fin r) K ℂ)
    (hL:L*holeProj q=L):holeProj q*Lᴴ=Lᴴ:=by
  have e:=congrArg Matrix.conjTranspose hL
  simpa only [Matrix.conjTranspose_mul,(holeProj_hermitian q).eq] using e

theorem cofactorProj_left {r:ℕ}(q:K→ℂ)(hq:mass q=1)(L:Matrix (Fin r) K ℂ)
    (hL:L*holeProj q=L):holeProj q*cofactorProj q L=cofactorProj q L:=by
  unfold cofactorProj
  rw [Matrix.mul_sub,holeProj_idem q hq,←Matrix.mul_assoc,adjoint_hole_rows q L hL]

theorem cofactorProj_right {r:ℕ}(q:K→ℂ)(hq:mass q=1)(L:Matrix (Fin r) K ℂ)
    (hL:L*holeProj q=L):cofactorProj q L*holeProj q=cofactorProj q L:=by
  unfold cofactorProj
  rw [Matrix.sub_mul,holeProj_idem q hq,Matrix.mul_assoc,hL]

theorem cofactorProj_kills {r:ℕ}(q:K→ℂ)(L:Matrix (Fin r) K ℂ)
    (hL:L*holeProj q=L)(hn:L*Lᴴ=1):L*cofactorProj q L=0:=by
  unfold cofactorProj
  rw [Matrix.mul_sub,hL,←Matrix.mul_assoc,hn,Matrix.one_mul,sub_self]

theorem cofactorProj_idem {r:ℕ}(q:K→ℂ)(hq:mass q=1)(L:Matrix (Fin r) K ℂ)
    (hL:L*holeProj q=L)(hn:L*Lᴴ=1):cofactorProj q L*cofactorProj q L=cofactorProj q L:=by
  conv_lhs => rw [show cofactorProj q L=holeProj q-Lᴴ*L from rfl]
  simp only [Matrix.sub_mul,Matrix.mul_sub,holeProj_idem q hq,
    ←Matrix.mul_assoc,adjoint_hole_rows q L hL]
  have h1:Lᴴ*L*holeProj q=Lᴴ*L:=by rw [Matrix.mul_assoc,hL]
  have h2:Lᴴ*L*Lᴴ*L=Lᴴ*L:=by rw [Matrix.mul_assoc Lᴴ L Lᴴ,hn,Matrix.mul_one]
  rw [h1,h2]
  unfold cofactorProj
  abel

theorem cofactorProj_fixed {r:ℕ}(q:K→ℂ)(L:Matrix (Fin r) K ℂ)(z:K→ℂ)
    (hq:linf q z=0)(hL:L*ᵥz=0):cofactorProj q L*ᵥz=z:=by
  unfold cofactorProj
  rw [Matrix.sub_mulVec,holeProj_fixed q z hq,←Matrix.mulVec_mulVec,hL,Matrix.mulVec_zero,sub_zero]

#print axioms projector_unit_form_lower
#print axioms projector_unit_form_equal
#print axioms cofactorProj_idem
end
end SchmidtCollar
