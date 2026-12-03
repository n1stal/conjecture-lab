module
public import MatrixVectorGeometry
public import RelativeChartConditional

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 900000
variable {I J:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]

/-- Quantitative cross-block scalar alignment, extracted solely from
conditional second moments. No ambient-dimensional factor. -/
theorem cross_inner_lower (C:Matrix I J ℂ)(u:I→ℂ)(v:J→ℂ)(a b e δ:ℝ)
    (ha0:0≤a)(ha1:a≤1)(hb0:0≤b)(hb1:b≤1)(he:0≤e)(hδ:0≤δ)
    (hu:mass u≤a)(hv:mass v≤b)(hbd:b-mass v≤e)
    (hC:‖C‖^2≤a*b)
    (hA:‖C*Cᴴ-b •dyad u u‖≤δ)(hB:‖Cᴴ*C-a •dyad v v‖≤δ):
    (mass u*mass v)^2-(e+2*δ)≤normSq (linf u (C*ᵥv)):=by
  obtain ⟨w,r,hv',hn⟩:=normalized_or_zero v
  rcases hn with hn|hz
  · have mw:mass w=1:=by
      have h:=hn.2
      rw [linf_mass] at h
      exact_mod_cast h
    have mv:mass v=r^2:=by
      rw [←eNorm_sq v,hv',eNorm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn.1,eNorm_unit mw,mul_one]
    have vu:linf w v=(r:ℂ):=by rw [hv',linf_smul_r,hn.2,mul_one]
    have bform:(ses (a •dyad v v) w w).re=a*mass v:=by
      rw [ses_smul_matrix,dyad_real_form,vu,Complex.normSq_ofReal,←pow_two,mv]
    have h1:=matrix_form_frob_bound (Cᴴ*C-a •dyad v v) w
    rw [ses_sub_matrix,Complex.sub_re,bform,mw,mul_one] at h1
    have bformlow:a*mass v-δ≤(ses (Cᴴ*C) w w).re:=by
      have e1:|(ses (Cᴴ*C) w w).re-a*mass v|≤δ:=h1.trans hB
      linarith only [(abs_le.mp e1).1]
    have adb:a*(b-mass v)≤e:=by
      calc
        _≤1*(b-mass v):=mul_le_mul_of_nonneg_right ha1 (sub_nonneg.mpr hv)
        _≤e:=by linarith
    have resB:‖C*holeProj w‖^2≤e+δ:=by
      rw [frob_hole_projection_reduction C w mw]
      nlinarith only [hC,bformlow,adb]
    have aform:(ses (b •dyad u u) u u).re=b*(mass u)^2:=by
      rw [ses_smul_matrix,dyad_real_form,linf_mass,Complex.normSq_ofReal,←pow_two]
    have h2:=matrix_form_frob_bound (C*Cᴴ-b •dyad u u) u
    rw [ses_sub_matrix,Complex.sub_re,aform] at h2
    have h2':|(ses (C*Cᴴ) u u).re-b*(mass u)^2|≤δ*mass u:=
      h2.trans (mul_le_mul_of_nonneg_right hA (mass_nonneg _))
    have aformlow:b*(mass u)^2-δ*mass u≤mass (Cᴴ*ᵥu):=by
      rw [mass_adjoint_form]
      linarith only [(abs_le.mp h2').1]
    have errmass:mass (holeProj w*ᵥ(Cᴴ*ᵥu))≤(e+δ)*mass u:=by
      rw [Matrix.mulVec_mulVec]
      have h:=mass_mulVec_bound (holeProj w*Cᴴ) u
      have eq:holeProj w*Cᴴ=(C*holeProj w)ᴴ:=by
        rw [Matrix.conjTranspose_mul,(holeProj_hermitian w).eq]
      rw [eq,Matrix.frobenius_norm_conjTranspose] at h
      rw [eq]
      exact h.trans (mul_le_mul_of_nonneg_right resB (mass_nonneg _))
    have split:=unit_hole_projection_mass w (Cᴴ*ᵥu) mw
    have c0:b*(mass u)^2-(e+2*δ)*mass u≤normSq (linf w (Cᴴ*ᵥu)):=by
      nlinarith only [aformlow,errmass,split]
    have same:normSq (linf u (C*ᵥv))=mass v*normSq (linf w (Cᴴ*ᵥu)):=by
      rw [←linf_rect_adjoint C u v,hv',linf_smul_r,Complex.normSq_mul,Complex.normSq_ofReal,
        ←pow_two,←mv,←linf_conj w (Cᴴ*ᵥu),Complex.normSq_conj]
      rw [←hv']
    have c1:=mul_le_mul_of_nonneg_left c0 (mass_nonneg v)
    have prod:mass u*mass v≤1:=by
      have u1:mass u≤1:=hu.trans ha1
      have v1:mass v≤1:=hv.trans hb1
      simpa using mul_le_mul u1 v1 (mass_nonneg _) zero_le_one
    have c2:(e+2*δ)*(mass u*mass v)≤e+2*δ:=by
      have h:=mul_le_mul_of_nonneg_left prod (show 0≤e+2*δ by positivity)
      simpa using h
    have c3:(mass u*mass v)^2≤mass v*(b*(mass u)^2):=by
      have h:=mul_le_mul_of_nonneg_right hv (mul_nonneg (mass_nonneg v) (sq_nonneg (mass u)))
      nlinarith only [h]
    rw [same]
    nlinarith only [c1,c2,c3]
  · have vz:v=0:=by rw [hv',hz.1,Complex.ofReal_zero,zero_smul]
    rw [vz,Matrix.mulVec_zero,SchmidtTwo.linf_zero_right]
    simp [mass]
    linarith

theorem cross_inner_norm_lower (C:Matrix I J ℂ)(u:I→ℂ)(v:J→ℂ)(a b e δ:ℝ)
    (ha0:0≤a)(ha1:a≤1)(hb0:0≤b)(hb1:b≤1)(he:0≤e)(hδ:0≤δ)
    (hu:mass u≤a)(hv:mass v≤b)(hbd:b-mass v≤e)
    (hC:‖C‖^2≤a*b)
    (hA:‖C*Cᴴ-b •dyad u u‖≤δ)(hB:‖Cᴴ*C-a •dyad v v‖≤δ):
    mass u*mass v-Real.sqrt (e+2*δ)≤‖linf u (C*ᵥv)‖:=by
  apply sqrt_error_lower (norm_nonneg _) (mul_nonneg (mass_nonneg _) (mass_nonneg _)) (by positivity)
  rw [←Complex.normSq_eq_norm_sq]
  exact cross_inner_lower C u v a b e δ ha0 ha1 hb0 hb1 he hδ hu hv hbd hC hA hB
end
end SchmidtCollar
#print axioms SchmidtCollar.cross_inner_norm_lower
