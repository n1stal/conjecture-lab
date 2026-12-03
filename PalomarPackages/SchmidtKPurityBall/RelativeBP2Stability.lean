module
public import RelativeCrossInner
public import StackedPhysicalForm

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1400000
variable {K J A B I:Type*}[Fintype K][Fintype J][Fintype A][Fintype B][Fintype I]
  [DecidableEq K][DecidableEq J][DecidableEq A][DecidableEq B][DecidableEq I]

theorem trace_dyad_factor (L:Matrix J K ℂ)(u:K→ℂ):
    (dyad u u*(Lᴴ*L)).trace.re=mass (L*ᵥu):=by
  rw [←factor_compress_trace,←rectangular_map_dyad,trace_dyad,linf_mass,Complex.ofReal_re]

theorem chart_residual_nonneg {Ω:Type*}[Fintype Ω][Nonempty Ω](q:A×B→ℂ)(R:Mat A B)
    (hR:relativeProductPositive q R)(f:Ω→A×B→ℂ)(hp:∀x,IsProduct (f x))(ho:∀x,linf q (f x)=0):
    ∀x,0≤(ses R (f x) (f x)).re:=by
  intro x
  obtain ⟨a,b,e⟩:=hp x
  have h:=ho x
  rw [e] at h ⊢
  exact hR a b h

def relativeStabilityError(e:ℝ):ℝ:=
    (2+momentConstant 4)*e+2*Real.sqrt ((1+4*momentConstant 4)*e)

theorem relativeStabilityError_nonneg(e:ℝ)(he:0≤e):0≤relativeStabilityError e:=by
  unfold relativeStabilityError
  positivity [momentConstant_pos 4]
theorem relativeStabilityError_mono {e e':ℝ}(he:0≤e)(h:e≤e'):
    relativeStabilityError e≤relativeStabilityError e':=by
  unfold relativeStabilityError
  gcongr
  all_goals positivity [momentConstant_pos 4]

/-- Uniform genuine physical relative-BP2 spectral stability at every
rank-one hole, including product and arbitrarily singular Schmidt
orientations. The error depends only on the frame deficit, not dimensions. -/
theorem relative_BP2_top [Nonempty A][Nonempty B](q:A×B→ℂ)(hq:mass q=1)
    (H:Mat A B)(hh:H.IsHermitian)(hs:H*holeProj q=H)
    (hb:relativeKPositive 2 (holeProj q) H)(ht:H.trace.re=1):
    ∃p:A×B,1-relativeStabilityError (1-eFrob H)≤hh.eigenvalues p:=by
  let A0:=covariance (scaledChartA q)
  let B0:=covariance (scaledChartB q)
  let P:=holeProj q
  let e:ℝ:=1-eFrob H
  let Kc:=momentConstant 4
  have Kcp:0<Kc:=momentConstant_pos 4
  have hAB:A0+B0=P:=scaledChart_cov_sum q hq
  have hA:A0.PosSemidef:=covariance_psd _
  have hB:B0.PosSemidef:=covariance_psd _
  obtain ⟨L,hL⟩:=gram_factor_exists A0 hA
  obtain ⟨R,hR⟩:=gram_factor_exists B0 hB
  obtain ⟨u,hu,hprod,hr0,hr1⟩:=relative_residual_rank_one q hq H hh hs hb ht
  let D:=H-dyad u u
  let HA:=L*H*Lᴴ
  let HB:=R*H*Rᴴ
  let C:=L*H*Rᴴ
  let uA:=L*ᵥu
  let uB:=R*ᵥu
  let a:ℝ:=(H*A0).trace.re
  let b:ℝ:=(H*B0).trace.re
  have hD:D.IsHermitian:=hh.sub (dyad_self_hermitian u)
  have hDS:D*P=D:=by
    unfold D
    rw [Matrix.sub_mul,show H*P=H from hs,dyad_support_right P (holeProj_hermitian q) u hu]
  have he:0≤e:=hr0.trans hr1
  have a0:0≤a:=by
    unfold a A0
    rw [←cov_mean_form]
    exact expect_nonneg' _ (fun x=>relative_product_form_nonneg q H hb _ (scaledChartA_product q x) (scaledChartA_orthogonal q x))
  have b0:0≤b:=by
    unfold b B0
    rw [←cov_mean_form]
    exact expect_nonneg' _ (fun x=>relative_product_form_nonneg q H hb _ (scaledChartB_product q x) (scaledChartB_orthogonal q x))
  have ab1:a+b=1:=by
    unfold a b
    rw [←Complex.add_re,←Matrix.trace_add,←Matrix.mul_add,hAB,show H*P=H from hs,ht]
  have a1:a≤1:=by linarith
  have b1:b≤1:=by linarith
  have posA:=chart_residual_nonneg q D hprod (scaledChartA q) (scaledChartA_product q) (scaledChartA_orthogonal q)
  have posB:=chart_residual_nonneg q D hprod (scaledChartB q) (scaledChartB_product q) (scaledChartB_orthogonal q)
  have dA0:0≤(D*A0).trace.re:=by unfold A0;rw [←cov_mean_form];exact expect_nonneg' _ posA
  have dB0:0≤(D*B0).trace.re:=by unfold B0;rw [←cov_mean_form];exact expect_nonneg' _ posB
  have dsum:(D*A0).trace.re+(D*B0).trace.re=D.trace.re:=by
    rw [←Complex.add_re,←Matrix.trace_add,←Matrix.mul_add,hAB,hDS]
  have dA1:(D*A0).trace.re≤e:=by linarith [hr1]
  have dB1:(D*B0).trace.re≤e:=by linarith [hr1]
  have trA:(D*A0).trace.re=a-mass uA:=by
    unfold D a uA
    rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,←hL,trace_dyad_factor]
  have trB:(D*B0).trace.re=b-mass uB:=by
    unfold D b uB
    rw [Matrix.sub_mul,Matrix.trace_sub,Complex.sub_re,←hR,trace_dyad_factor]
  rw [trA] at dA0
  rw [trB] at dB0
  have ma:mass uA≤a:=by linarith
  have mb:mass uB≤b:=by linarith
  have msum0:mass uA+mass uB≤1:=by linarith
  have msum1:1-e≤mass uA+mass uB:=by
    rw [trA,trB] at dsum
    linarith [hr1]
  have eDiagA:L*D*Lᴴ=HA-dyad uA uA:=by
    unfold D HA uA
    rw [Matrix.mul_sub,Matrix.sub_mul,←rectangular_map_dyad]
  have eDiagB:R*D*Rᴴ=HB-dyad uB uB:=by
    unfold D HB uB
    rw [Matrix.mul_sub,Matrix.sub_mul,←rectangular_map_dyad]
  have diagA:‖HA-dyad uA uA‖≤Kc*e:=by
    have l:=compressed_moment_bound (scaledChartA_holo q) D hD posA L hL
    rw [eDiagA] at l
    exact l.trans (mul_le_mul_of_nonneg_left dA1 Kcp.le)
  have diagB:‖HB-dyad uB uB‖≤Kc*e:=by
    have l:=compressed_moment_bound (scaledChartB_holo q) D hD posB R hR
    rw [eDiagB] at l
    exact l.trans (mul_le_mul_of_nonneg_left dB1 Kcp.le)
  obtain ⟨def0,def1⟩:=scaled_chart_cross_deficit q hq H hh hb hs ht
  have crossSq:‖C‖^2≤a*b:=by
    unfold C
    rw [cross_factor_norm_sq L R H hh,hL,hR]
    exact sub_nonneg.mp def0
  have Cstar:Cᴴ=R*H*Lᴴ:=by
    unfold C
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hh.eq,Matrix.mul_assoc]
  have condA:‖b •HA-C*Cᴴ‖≤Kc*e:=by
    have l:=conditional_cross_moment q H hh hb _ _ (scaledChartA_holo q)
      (scaledChartA_product q) (scaledChartB_product q)
      (scaledChartA_orthogonal q) (scaledChartB_orthogonal q) L R hL hR
    exact l.trans (mul_le_mul_of_nonneg_left def1 Kcp.le)
  have condB:‖a •HB-Cᴴ*C‖≤Kc*e:=by
    have l:=conditional_cross_moment q H hh hb _ _ (scaledChartB_holo q)
      (scaledChartB_product q) (scaledChartA_product q)
      (scaledChartB_orthogonal q) (scaledChartA_orthogonal q) R L hR hL
    change ‖a •HB-(R*H*Lᴴ)*(R*H*Lᴴ)ᴴ‖≤Kc*frameDefect H B0 A0 at l
    rw [←Cstar,Matrix.conjTranspose_conjTranspose,frameDefect_symm H B0 A0] at l
    exact l.trans (mul_le_mul_of_nonneg_left def1 Kcp.le)
  have crossA:=cross_dyad_error HA (C*Cᴴ) uA b (Kc*e) b0 b1 (mul_nonneg Kcp.le he) diagA condA
  have crossB:=cross_dyad_error HB (Cᴴ*C) uB a (Kc*e) a0 a1 (mul_nonneg Kcp.le he) diagB condB
  have bd:b-mass uB≤e:=by rw [←trB];exact dB1
  have cross:=cross_inner_norm_lower C uA uB a b e (2*(Kc*e)) a0 a1 b0 b1 he
    (by positivity) ma mb bd crossSq crossA crossB
  have ce:e+2*(2*(Kc*e))=(1+4*Kc)*e:=by ring
  rw [ce] at cross
  obtain ⟨c,hc,hphase⟩:=phase_scalar (linf uA (C*ᵥuB))
  let z:=Lᴴ*ᵥuA+c •(Rᴴ*ᵥuB)
  have zMass:mass z≤1:=
    (stacked_vector_mass_bound L R P (holeProj_hermitian q) (holeProj_idem q hq)
      (by rw [hL,hR,hAB]) uA uB c hc).trans msum0
  have form:(ses H z z).re=(ses HA uA uA).re+(ses HB uB uB).re+2*‖linf uA (C*ᵥuB)‖:=by
    unfold z
    rw [stacked_form H L R hh uA uB c hc]
    change _ + _ + 2*(c*linf uA (C*ᵥuB)).re=_
    rw [hphase]
  have dAl:=diag_dyad_form_lower HA uA (Kc*e) diagA
  have dBl:=diag_dyad_form_lower HB uB (Kc*e) diagB
  have form1:(mass uA+mass uB)^2-(Kc*e)*(mass uA+mass uB)-2*Real.sqrt ((1+4*Kc)*e)≤(ses H z z).re:=by
    rw [form]
    nlinarith only [dAl,dBl,cross]
  have form2:1-2*e≤(mass uA+mass uB)^2:=by
    nlinarith only [msum1,sq_nonneg (mass uA+mass uB-1)]
  have pay:(Kc*e)*(mass uA+mass uB)≤Kc*e:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left msum0 (mul_nonneg Kcp.le he)
  have target:1-relativeStabilityError e≤(ses H z z).re:=by
    unfold relativeStabilityError
    change 1-((2+Kc)*e+2*Real.sqrt ((1+4*Kc)*e))≤_
    nlinarith only [form1,form2,pay]
  obtain ⟨p,_,hmax⟩:=exists_max_image (univ:Finset (A×B)) hh.eigenvalues univ_nonempty
  have top0:0≤hh.eigenvalues p:=by
    by_contra! hneg
    have sum0:(∑i,hh.eigenvalues i)≤0:=sum_nonpos (fun i _=>(hmax i (mem_univ i)).trans hneg.le)
    have spec:H=specM hh.eigenvectorUnitary hh.eigenvalues:=by
      simpa [specM,Matrix.star_eq_conjTranspose,Unitary.conjStarAlgAut_apply,Function.comp_def] using hh.spectral_theorem
    rw [←specM_trace hh.eigenvectorUnitary,←spec,ht] at sum0
    linarith
  have fup:=spectral_form_upper H hh (hh.eigenvalues p) (fun i=>hmax i (mem_univ _)) z
  refine ⟨p,?_⟩
  exact target.trans (fup.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left zMass top0))

end
end SchmidtCollar
#print axioms SchmidtCollar.relative_BP2_top
