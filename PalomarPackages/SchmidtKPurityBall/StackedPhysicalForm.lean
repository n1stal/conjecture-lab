module
public import MatrixVectorGeometry

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 850000
variable {K:Type*}[Fintype K][DecidableEq K]

def stackMatrix(L R:Matrix K K ℂ):Matrix (K⊕K) K ℂ:=fun i j=>Sum.elim (fun a=>L a j) (fun a=>R a j) i

theorem stackMatrix_gram(L R:Matrix K K ℂ):
    (stackMatrix L R)ᴴ*stackMatrix L R=Lᴴ*L+Rᴴ*R:=by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.add_apply,Fintype.sum_sum_type,stackMatrix]
  rfl

def stackVector(u v:K→ℂ):K⊕K→ℂ:=Sum.elim u v
theorem stackVector_mass(u v:K→ℂ):mass (stackVector u v)=mass u+mass v:=by
  simp [mass,stackVector,Fintype.sum_sum_type]

theorem stack_adjoint_action(L R:Matrix K K ℂ)(u v:K→ℂ):
    (stackMatrix L R)ᴴ*ᵥstackVector u v=Lᴴ*ᵥu+Rᴴ*ᵥv:=by
  funext i
  simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Fintype.sum_sum_type,
    stackMatrix,stackVector,Pi.add_apply]
  rfl

theorem stacked_vector_mass_bound(L R P:Matrix K K ℂ)(hp:P.IsHermitian)(hi:P*P=P)
    (hg:Lᴴ*L+Rᴴ*R=P)(u v:K→ℂ)(c:ℂ)(hc:‖c‖=1):
    mass (Lᴴ*ᵥu+c •(Rᴴ*ᵥv))≤mass u+mass v:=by
  let J:=stackMatrix L R
  let w:=stackVector u (c •v)
  have hJ:Jᴴ*J=P:=by unfold J;rw [stackMatrix_gram,hg]
  have h:=projection_adjoint_contract J P hp hi hJ w
  have h1:= (sq_le_sq₀ (eNorm_nonneg _) (eNorm_nonneg _)).mpr h
  rw [eNorm_sq,eNorm_sq,show w=stackVector u (c •v) from rfl,show J=stackMatrix L R from rfl,
    stack_adjoint_action,stackVector_mass,Matrix.mulVec_smul] at h1
  have e:mass (c •v)=mass v:=by rw [←eNorm_sq (c •v),eNorm_smul,hc,one_mul,eNorm_sq]
  rwa [e] at h1

theorem ses_rect_cross(H L R:Matrix K K ℂ)(u v:K→ℂ):
    ses H (Lᴴ*ᵥu) (Rᴴ*ᵥv)=linf u ((L*H*Rᴴ)*ᵥv):=by
  unfold ses linf
  rw [Matrix.star_mulVec,Matrix.conjTranspose_conjTranspose,←Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

theorem stacked_form(H L R:Matrix K K ℂ)(hh:H.IsHermitian)
    (u v:K→ℂ)(c:ℂ)(hc:‖c‖=1):
    (ses H (Lᴴ*ᵥu+c •(Rᴴ*ᵥv)) (Lᴴ*ᵥu+c •(Rᴴ*ᵥv))).re=
      (ses (L*H*Lᴴ) u u).re+(ses (R*H*Rᴴ) v v).re+
        2*(c*linf u ((L*H*Rᴴ)*ᵥv)).re:=by
  let x:=Lᴴ*ᵥu
  let y:=Rᴴ*ᵥv
  have hunit:conj c*c=1:=by rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  have hx:ses H x x=ses (L*H*Lᴴ) u u:=ses_rect_cross H L L u u
  have hy:ses H y y=ses (R*H*Rᴴ) v v:=ses_rect_cross H R R v v
  have hcxy:ses H x y=linf u ((L*H*Rᴴ)*ᵥv):=ses_rect_cross H L R u v
  have hq:ses H (x+c •y) (x+c •y)=ses H x x+ses H y y+c*ses H x y+conj (c*ses H x y):=by
    simp only [ses_addl,ses_addr,ses_smull,ses_smulr,map_mul]
    rw [←conj_ses hh x y]
    calc
      _=ses H x x+(conj c*c)*ses H y y+c*ses H x y+conj c*conj (ses H x y):=by ring
      _=_:=by rw [hunit,one_mul]
  change (ses H (x+c •y) (x+c •y)).re=_
  rw [hq,hx,hy,hcxy,Complex.add_re,Complex.add_re,Complex.add_re,Complex.conj_re]
  ring

theorem diag_dyad_form_lower(H:Matrix K K ℂ)(u:K→ℂ)(e:ℝ)(h:‖H-dyad u u‖≤e):
    (mass u)^2-e*mass u≤(ses H u u).re:=by
  have hb:=matrix_form_frob_bound (H-dyad u u) u
  rw [ses_sub_matrix,Complex.sub_re,dyad_real_form,linf_mass,Complex.normSq_ofReal,←pow_two] at hb
  have h2:=hb.trans (mul_le_mul_of_nonneg_right h (mass_nonneg u))
  linarith [(abs_le.mp h2).1]

theorem cross_dyad_error(H C:Matrix K K ℂ)(u:K→ℂ)(b E:ℝ)(hb0:0≤b)(hb1:b≤1)(he:0≤E)
    (hd:‖H-dyad u u‖≤E)(hc:‖b •H-C‖≤E):
    ‖C-b •dyad u u‖≤2*E:=by
  have e:C-b •dyad u u=(C-b •H)+b •(H-dyad u u):=by rw [smul_sub];abel
  rw [e]
  calc
    _≤‖C-b •H‖+‖b •(H-dyad u u)‖:=norm_add_le _ _
    _≤E+b*E:=by
      rw [norm_sub_rev C (b •H),norm_smul,Real.norm_eq_abs,abs_of_nonneg hb0]
      exact add_le_add hc (mul_le_mul_of_nonneg_left hd hb0)
    _≤_:=by nlinarith only [mul_le_mul_of_nonneg_right hb1 he]

end
end SchmidtCollar
#print axioms SchmidtCollar.stacked_vector_mass_bound
#print axioms SchmidtCollar.stacked_form
