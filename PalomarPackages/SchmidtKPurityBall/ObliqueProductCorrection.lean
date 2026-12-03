module
public import RectFrobNorm

@[expose] public section
open Finset Matrix Complex PPTBoundary
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 700000
variable {K I:Type*}[Fintype K][DecidableEq K][Fintype I][DecidableEq I]

def orthoCompProj(Q:Matrix K I ℂ):Matrix K K ℂ:=1-Q*Qᴴ
theorem orthoCompProj_hermitian(Q:Matrix K I ℂ):(orthoCompProj Q).IsHermitian:=by
  unfold orthoCompProj Matrix.IsHermitian
  simp
theorem orthoCompProj_idem(Q:Matrix K I ℂ)(hq:Qᴴ*Q=1):
    orthoCompProj Q*orthoCompProj Q=orthoCompProj Q:=by
  unfold orthoCompProj
  have e:Q*Qᴴ*(Q*Qᴴ)=Q*Qᴴ:=by
    calc
      _ = Q*(Qᴴ*Q)*Qᴴ:=by simp only [Matrix.mul_assoc]
      _ = _:=by rw [hq,Matrix.mul_one]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,e,sub_self,sub_zero]
theorem orthoCompProj_psd(Q:Matrix K I ℂ)(hq:Qᴴ*Q=1):(orthoCompProj Q).PosSemidef:=by
  have h:=Matrix.posSemidef_conjTranspose_mul_self (orthoCompProj Q)
  rwa [(orthoCompProj_hermitian Q).eq,orthoCompProj_idem Q hq] at h

def oblique(Q P:Matrix K I ℂ):Matrix K K ℂ:=1-P*(Qᴴ*P)⁻¹*Qᴴ
theorem oblique_isUnit(Q P:Matrix K I ℂ)(hq:Qᴴ*Q=1){δ:ℝ}
    (hd:‖P-Q‖≤δ)(hδ:δ<1):IsUnit (Qᴴ*P):=by
  have e:Qᴴ*P-1=Qᴴ*(P-Q):=by rw [Matrix.mul_sub,hq]
  apply frob_near_id_isUnit (Qᴴ*P) δ _ hδ
  rw [e]
  apply le_trans (frob_left_contract Qᴴ (P-Q) _ ) hd
  simpa only [Matrix.conjTranspose_conjTranspose,orthoCompProj] using orthoCompProj_psd Q hq

theorem oblique_left_zero(Q P:Matrix K I ℂ)(hu:IsUnit (Qᴴ*P)):
    Qᴴ*oblique Q P=0:=by
  have hinv:Qᴴ*P*(Qᴴ*P)⁻¹=1:=(Qᴴ*P).mul_nonsing_inv ((Qᴴ*P).isUnit_iff_isUnit_det.mp hu)
  unfold oblique
  rw [Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,←Matrix.mul_assoc,hinv,Matrix.one_mul,sub_self]

theorem oblique_fix_comp(Q P:Matrix K I ℂ)(hq:Qᴴ*Q=1):
    oblique Q P*orthoCompProj Q=orthoCompProj Q:=by
  have h:Qᴴ*orthoCompProj Q=0:=by
    unfold orthoCompProj
    rw [Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,hq,Matrix.one_mul,sub_self]
  unfold oblique
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc (P*(Qᴴ*P)⁻¹),h,Matrix.mul_zero,sub_zero]

theorem oblique_onQ(Q P:Matrix K I ℂ)(hq:Qᴴ*Q=1)(hu:IsUnit (Qᴴ*P)):
    oblique Q P*Q=-(orthoCompProj Q*(P-Q)*(Qᴴ*P)⁻¹):=by
  have h0:orthoCompProj Q*Q=0:=by
    unfold orthoCompProj
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc Q,hq,Matrix.mul_one,sub_self]
  have hinv:Qᴴ*P*(Qᴴ*P)⁻¹=1:=(Qᴴ*P).mul_nonsing_inv ((Qᴴ*P).isUnit_iff_isUnit_det.mp hu)
  have e:Q*Qᴴ*P*(Qᴴ*P)⁻¹=Q:=by
    calc
      _=Q*(Qᴴ*P*(Qᴴ*P)⁻¹):=by simp only [Matrix.mul_assoc]
      _=_:=by rw [hinv,Matrix.mul_one]
  rw [Matrix.mul_sub,h0,sub_zero]
  unfold oblique orthoCompProj
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc (P*(Qᴴ*P)⁻¹),hq,Matrix.mul_one,
    Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,e,neg_sub]

theorem oblique_error(Q P:Matrix K I ℂ)(hq:Qᴴ*Q=1)(hu:IsUnit (Qᴴ*P)):
    oblique Q P*(oblique Q P)ᴴ-orthoCompProj Q=
      (oblique Q P*Q)*(oblique Q P*Q)ᴴ:=by
  let T:=oblique Q P
  let S:=orthoCompProj Q
  have hs: T*S=S:=oblique_fix_comp Q P hq
  have hsheng:S*Tᴴ=S:=by
    have t:=congrArg Matrix.conjTranspose hs
    rwa [Matrix.conjTranspose_mul,(orthoCompProj_hermitian Q).eq] at t
  have e:S+Q*Qᴴ=1:=by unfold S orthoCompProj;abel
  change T*Tᴴ-S=(T*Q)*(T*Q)ᴴ
  calc
    _=T*(1:Matrix K K ℂ)*Tᴴ-S:=by rw [Matrix.mul_one]
    _=T*(S+Q*Qᴴ)*Tᴴ-S:=by rw [e]
    _=_:=by
      rw [Matrix.mul_add,Matrix.add_mul,hs,hsheng,Matrix.conjTranspose_mul]
      have h:T*(Q*Qᴴ)*Tᴴ=T*Q*(Qᴴ*Tᴴ):=by simp only [Matrix.mul_assoc]
      rw [h]
      abel

theorem oblique_covariance_error(Q P:Matrix K I ℂ)(hq:Qᴴ*Q=1){δ:ℝ}
    (hd:‖P-Q‖≤δ)(hδ:δ<1):
    (oblique Q P*(oblique Q P)ᴴ-orthoCompProj Q).PosSemidef∧
    ‖oblique Q P*(oblique Q P)ᴴ-orthoCompProj Q‖≤(δ/(1-δ))^2:=by
  have hu:=oblique_isUnit Q P hq hd hδ
  let S:=orthoCompProj Q
  have hs:S.IsHermitian:=orthoCompProj_hermitian Q
  have hi:S*S=S:=orthoCompProj_idem Q hq
  have hp:(1-Sᴴ*S).PosSemidef:=by
    rw [hs.eq,hi]
    have e:1-S=Q*Qᴴ:=by unfold S orthoCompProj;abel
    rw [e]
    exact Matrix.posSemidef_self_mul_conjTranspose Q
  have h0:‖S*(P-Q)‖≤δ:=(frob_left_contract S _ hp).trans hd
  have h1:‖Qᴴ*P-1‖≤δ:=by
    have e:Qᴴ*P-1=Qᴴ*(P-Q):=by rw [Matrix.mul_sub,hq]
    rw [e]
    apply (frob_left_contract Qᴴ _ _).trans hd
    rw [Matrix.conjTranspose_conjTranspose]
    exact orthoCompProj_psd Q hq
  have h2:=frob_near_id_inverse_right (Qᴴ*P) (S*(P-Q)) δ h1 hδ
  have h3:‖oblique Q P*Q‖≤δ/(1-δ):=by
    rw [oblique_onQ Q P hq hu,norm_neg]
    exact h2.trans (div_le_div_of_nonneg_right h0 (by linarith))
  rw [oblique_error Q P hq hu]
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose _,?_⟩
  calc
    _≤‖oblique Q P*Q‖*‖(oblique Q P*Q)ᴴ‖:=Matrix.frobenius_norm_mul _ _
    _≤_:=by
      rw [Matrix.frobenius_norm_conjTranspose,←pow_two]
      exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h3)).mpr h3
end
end SchmidtCollar
#print axioms SchmidtCollar.oblique_covariance_error
