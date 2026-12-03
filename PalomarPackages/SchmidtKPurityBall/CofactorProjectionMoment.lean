module
public import CofactorMoment
public import ProjectionUnitForms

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
set_option maxHeartbeats 1100000
variable {K Ω:Type*}[Fintype K][DecidableEq K][Fintype Ω][Nonempty Ω]

theorem covariance_supported_projection (P:Matrix K K ℂ)(hp:P.IsHermitian)
    (z:Ω→K→ℂ)(h:∀x,P*ᵥz x=z x):
    P*covariance z=covariance z ∧ covariance z*P=covariance z:=by
  have e:P*covariance z=covariance z:=by
    rw [covariance_eq_sum,Matrix.mul_smul,Matrix.mul_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    unfold dyad
    rw [Matrix.mul_vecMulVec,h x]
  have t:=congrArg Matrix.conjTranspose e
  rw [Matrix.conjTranspose_mul,hp.eq,(covariance_psd z).isHermitian.eq] at t
  exact ⟨e,t⟩

theorem cofactorSamples_support {r:ℕ}(q:K→ℂ)(L:Matrix (Fin r) K ℂ)(z:Ω→K→ℂ)
    (hz:∀x,linf q (z x)=0):
    ∀x:Fin (r+1)→Ω,cofactorProj q L*ᵥcofactorSamples L z x=cofactorSamples L z x:=by
  intro x
  apply cofactorProj_fixed
  · exact cofactorVec_hole L q _ (fun j=>hz (x j))
  · exact cofactorVec_killed L _

theorem augRows_orthonormal {r:ℕ}(L:Matrix (Fin r) K ℂ)(h:K→ℂ)
    (hLL:L*Lᴴ=1)(hm:mass h=1)(hk:L*ᵥh=0):
    augRows L h*(augRows L h)ᴴ=1:=by
  ext a b
  refine Fin.cases ?_ (fun i=>?_) a
  · refine Fin.cases ?_ (fun j=>?_) b
    · have e:=linf_mass h
      rw [hm,Complex.ofReal_one] at e
      simpa [augRows,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
        linf,dotProduct,Pi.star_apply,Complex.star_def] using e
    · have e:=congrArg conj (congrFun hk j)
      simp only [Matrix.mulVec,dotProduct,Pi.zero_apply,map_sum,map_mul,map_zero] at e
      simpa [augRows,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
        mul_comm,Ne.symm (Fin.succ_ne_zero j)] using e
  · refine Fin.cases ?_ (fun j=>?_) b
    · have e:=congrFun hk i
      simpa [augRows,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
        Matrix.mulVec,dotProduct,Fin.succ_ne_zero] using e
    · have e:=congrArg (fun M:Matrix (Fin r) (Fin r) ℂ=>M i j) hLL
      simpa [augRows,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using e

theorem augRows_hole {r:ℕ}(q:K→ℂ)(L:Matrix (Fin r) K ℂ)(h:K→ℂ)
    (hL:L*holeProj q=L)(hh:holeProj q*ᵥh=h):
    augRows L h*holeProj q=augRows L h:=by
  have e:=congrArg star hh
  rw [Matrix.star_mulVec,(holeProj_hermitian q).eq] at e
  ext a j
  refine Fin.cases ?_ (fun i=>?_) a
  · have h:=congrFun e j
    simpa [augRows,Matrix.mul_apply,Matrix.vecMul,dotProduct,Pi.star_apply,Complex.star_def] using h
  · have h:=congrArg (fun M:Matrix (Fin r) K ℂ=>M i j) hL
    simpa [augRows,Matrix.mul_apply] using h

theorem cofactor_augRows_unit {r:ℕ}(q:K→ℂ)(hq:mass q=1)(L:Matrix (Fin r) K ℂ)
    (hL:L*holeProj q=L)(hLL:L*Lᴴ=1)(h:K→ℂ)(hm:mass h=1)
    (hf:cofactorProj q L*ᵥh=h):
    augRows L h*(augRows L h)ᴴ=1 ∧ augRows L h*holeProj q=augRows L h:=by
  have hqf:holeProj q*ᵥh=h:=by
    rw [←hf,Matrix.mulVec_mulVec,cofactorProj_left q hq L hL,hf]
  have hLf:L*ᵥh=0:=by
    rw [←hf,Matrix.mulVec_mulVec,cofactorProj_kills q L hL hLL,Matrix.zero_mulVec]
  exact ⟨augRows_orthonormal L h hLL hm hLf,augRows_hole q L h hL hqf⟩

/-- Uniform covariance lower bound for the exact cofactor product
chart. The number of local coordinates is unrestricted. -/
theorem cofactor_covariance_lower {r:ℕ}(q:K→ℂ)(hq:mass q=1)(L:Matrix (Fin r) K ℂ)
    (hL:L*holeProj q=L)(hLL:L*Lᴴ=1)(z:Ω→K→ℂ)(hz:∀x,linf q (z x)=0)
    (b:ℝ)(hb:0≤b)(hM:(covariance z-b •holeProj q).PosSemidef):
    (covariance (cofactorSamples L z)-(((r+1).factorial:ℝ)*b^(r+1)) •cofactorProj q L).PosSemidef:=by
  let P:=cofactorProj q L
  let C:=covariance (cofactorSamples L z)
  have ph:P.IsHermitian:=cofactorProj_herm q L
  have pi:P*P=P:=cofactorProj_idem q hq L hL hLL
  have s:=covariance_supported_projection P ph (cofactorSamples L z) (cofactorSamples_support q L z hz)
  apply projector_unit_form_lower C P (covariance_psd _).isHermitian ph pi s.1 s.2
  intro h hm hf
  let R:=augRows L h
  have au:=cofactor_augRows_unit q hq L hL hLL h hm hf
  have E:=hM.mul_mul_conjTranspose_same R
  have e:(R*(covariance z-b •holeProj q)*Rᴴ)=R*covariance z*Rᴴ-b •(1:Matrix (Fin (r+1)) (Fin (r+1)) ℂ):=by
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,
      show R*holeProj q=R from au.2,show R*Rᴴ=1 from au.1]
  rw [e] at E
  have d:=det_ge_scalar (R*covariance z*Rᴴ) b hb E
  rw [Fintype.card_fin] at d
  change ((r+1).factorial:ℝ)*b^(r+1)≤(ses (covariance (cofactorSamples L z)) h h).re
  rw [cofactor_covariance_form,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left d (by positivity)

/-- Exact covariance k! P_S at the full isotropic product frame
on the rank-one hole. This includes all finite coordinate types. -/
theorem cofactor_covariance_identity {r:ℕ}(q:K→ℂ)(hq:mass q=1)(L:Matrix (Fin r) K ℂ)
    (hL:L*holeProj q=L)(hLL:L*Lᴴ=1)(z:Ω→K→ℂ)(hz:∀x,linf q (z x)=0)
    (hM:covariance z=holeProj q):
    covariance (cofactorSamples L z)=((r+1).factorial:ℝ) •cofactorProj q L:=by
  let P:=cofactorProj q L
  let C:=covariance (cofactorSamples L z)
  have ph:P.IsHermitian:=cofactorProj_herm q L
  have pi:P*P=P:=cofactorProj_idem q hq L hL hLL
  have s:=covariance_supported_projection P ph (cofactorSamples L z) (cofactorSamples_support q L z hz)
  apply projector_unit_form_equal C P (covariance_psd _).isHermitian ph pi s.1 s.2
  intro h hm hf
  have au:=cofactor_augRows_unit q hq L hL hLL h hm hf
  change (ses (covariance (cofactorSamples L z)) h h).re=_
  rw [cofactor_covariance_form,hM,au.2,au.1,Matrix.det_one,mul_one,Complex.natCast_re]

#print axioms cofactor_covariance_lower
#print axioms cofactor_covariance_identity
end
end SchmidtCollar
