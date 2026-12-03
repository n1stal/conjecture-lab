module
public import RelativeConeBall

@[expose] public section
open Finset Matrix Complex PPTBoundary SchmidtTwo SchmidtK QubitCollar
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
namespace SchmidtCollar
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1500000
variable {A B K Ω Ξ:Type*}[Fintype A][Fintype B][Fintype K]
  [DecidableEq A][DecidableEq B][DecidableEq K][Fintype Ω][Nonempty Ω][Fintype Ξ][Nonempty Ξ]

def IsProduct(z:A×B→ℂ):Prop:=∃a:A→ℂ,∃b:B→ℂ,z=prodVec a b

theorem product_smul(c:ℂ){z:A×B→ℂ}(hz:IsProduct z):IsProduct (c •z):=by
  obtain ⟨a,b,rfl⟩:=hz
  refine ⟨c •a,b,?_⟩
  ext i;simp [prodVec,mul_assoc]

def scaledChartA (q:A×B→ℂ)(x:ChartVar A B→NoiseΩ):A×B→ℂ:=
  (1/2:ℂ) •finiteChartAOn q x
def scaledChartB (q:A×B→ℂ)(x:ChartVar B A→NoiseΩ):A×B→ℂ:=
  (1/2:ℂ) •finiteChartBOn q x

theorem scaledChartA_product (q:A×B→ℂ)(x:ChartVar A B→NoiseΩ):IsProduct (scaledChartA q x):=
  product_smul _ (finiteChartA_product q (chartSampleEquiv A B x))
theorem scaledChartB_product (q:A×B→ℂ)(x:ChartVar B A→NoiseΩ):IsProduct (scaledChartB q x):=
  product_smul _ (finiteChartB_product q (chartSampleEquiv B A x))
theorem scaledChartA_orthogonal (q:A×B→ℂ)(x:ChartVar A B→NoiseΩ):
    linf q (scaledChartA q x)=0:=by
  rw [scaledChartA,linf_smul_r]
  change (1/2:ℂ)*linf q (finiteChartA q (chartSampleEquiv A B x))=0
  rw [finiteChartA_orthogonal,mul_zero]
theorem scaledChartB_orthogonal (q:A×B→ℂ)(x:ChartVar B A→NoiseΩ):
    linf q (scaledChartB q x)=0:=by
  rw [scaledChartB,linf_smul_r]
  change (1/2:ℂ)*linf q (finiteChartB q (chartSampleEquiv B A x))=0
  rw [finiteChartB_orthogonal,mul_zero]

theorem scaledChartA_holo(q:A×B→ℂ):HoloPoly 4 (scaledChartA q):=
  HoloPoly_linear (finiteChartA_holomorphic q) ((1/2:ℂ) •LinearMap.id)
theorem scaledChartB_holo(q:A×B→ℂ):HoloPoly 4 (scaledChartB q):=
  HoloPoly_linear (finiteChartB_holomorphic q) ((1/2:ℂ) •LinearMap.id)

theorem covariance_half (z:Ω→K→ℂ):covariance (fun x=>(1/2:ℂ) •z x)=(1/4:ℝ) •covariance z:=by
  ext i j
  have e(x:Ω):((1/2:ℂ) •z x) i*conj (((1/2:ℂ) •z x) j)=
      (1/4:ℂ)*(z x i*conj (z x j)):=by
    have c:conj (1/2:ℂ)=(1/2:ℂ):=by
      rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.conj_ofReal]
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,c]
    ring
  simp only [covariance,Matrix.smul_apply,Complex.real_smul]
  change (𝔼 x,((1/2:ℂ) •z x) i*conj (((1/2:ℂ) •z x) j))=
    ((1/4:ℝ):ℂ)*(𝔼 x,z x i*conj (z x j))
  simp_rw [e]
  rw [←Finset.mul_expect]
  norm_num

theorem scaledChart_cov_sum(q:A×B→ℂ)(hq:mass q=1):
    covariance (scaledChartA q)+covariance (scaledChartB q)=holeProj q:=by
  unfold scaledChartA scaledChartB
  rw [covariance_half,covariance_half,←smul_add,chartAOn_covariance,chartBOn_covariance,
    finiteChart_covariance_sum,hq,one_smul,smul_smul,show (1/4:ℝ)*4=1 by norm_num,one_smul]
  rfl

theorem cov_mean_form(H:Matrix K K ℂ)(z:Ω→K→ℂ):
    (𝔼 x,(ses H (z x) (z x)).re)=(H*covariance z).trace.re:=by
  rw [covariance_mean_trace,expect_re]

theorem relative_product_form_nonneg(q:A×B→ℂ)(H:Mat A B)
    (hb:relativeKPositive 2 (holeProj q) H)(v:A×B→ℂ)(hp:IsProduct v)(ho:linf q v=0):
    0≤(ses H v v).re:=by
  obtain ⟨a,b,rfl⟩:=hp
  exact hb _ (holeProj_fixed q _ ho) (rankK_prod 2 (by omega) a b)

theorem relative_pair_gram(q:A×B→ℂ)(H:Mat A B)(hh:H.IsHermitian)
    (hb:relativeKPositive 2 (holeProj q) H)(u v:A×B→ℂ)
    (hu:IsProduct u)(hv:IsProduct v)(ou:linf q u=0)(ov:linf q v=0):
    normSq (ses H u v)≤(ses H u u).re*(ses H v v).re:=by
  obtain ⟨a,b,rfl⟩:=hu
  obtain ⟨c,d,rfl⟩:=hv
  let u:=prodVec a b
  let v:=prodVec c d
  let G:Matrix (Fin 2) (Fin 2) ℂ:=!![ses H u u,ses H u v;ses H v u,ses H v v]
  have gh:G.IsHermitian:=by
    ext i j;fin_cases i <;> fin_cases j <;> simp only [G,conjTranspose_apply,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,Matrix.cons_val]
    all_goals exact conj_ses hh _ _
  have gp:G.PosSemidef:=Matrix.PosSemidef.of_dotProduct_mulVec_nonneg gh (fun z=>by
    change 0≤ses G z z
    rw [Complex.nonneg_iff]
    refine ⟨?_,(ses_diag_im gh z).symm⟩
    rw [show ses G z z=ses H (z 0 •u+z 1 •v) (z 0 •u+z 1 •v) from gram_quadratic H u v z]
    apply hb
    · rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
        holeProj_fixed q u ou,holeProj_fixed q v ov]
    · exact rankTwo_rankK le_rfl (rankTwo_pair a c b d _ _))
  have hd:= (Complex.nonneg_iff.mp gp.det_nonneg).1
  rw [Matrix.det_fin_two] at hd
  change 0≤(ses H u u*ses H v v-ses H u v*ses H v u).re at hd
  rw [←conj_ses hh u v,Complex.mul_conj,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,
    ses_diag_im hh u,ses_diag_im hh v,zero_mul,sub_zero] at hd
  linarith

theorem dyad_real_form(u v:K→ℂ):(ses (dyad u u) v v).re=normSq (linf v u):=by
  rw [ses_dyad,mul_comm,Complex.mul_conj,Complex.ofReal_re,←linf_conj u v,Complex.normSq_conj]

theorem dyad_support_right(P:Matrix K K ℂ)(hp:P.IsHermitian)(u:K→ℂ)(hu:P*ᵥu=u):
    dyad u u*P=dyad u u:=by
  have e:P*dyad u u=dyad u u:=by
    rw [dyad,Matrix.mul_vecMulVec,hu]
  have e':=(congrArg Matrix.conjTranspose e)
  rwa [Matrix.conjTranspose_mul,(dyad_self_hermitian u).eq,hp.eq] at e'

theorem ses_sandwich_cov (H:Matrix K K ℂ)(hh:H.IsHermitian)(z:Ω→K→ℂ)(v:K→ℂ):
    (ses (H*covariance z*H) v v).re=𝔼 x,normSq (ses H v (z x)):=by
  have e:ses (H*covariance z*H) v v=ses (covariance z) (H*ᵥv) (H*ᵥv):=by
    symm
    change linf (H*ᵥv) (covariance z*ᵥ(H*ᵥv))=linf v ((H*covariance z*H)*ᵥv)
    rw [linf_hermitian_adj H hh,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  rw [e,covariance_ses,expect_re]
  apply expect_congr rfl
  intro x _
  rw [linf_hermitian_adj H hh,Complex.mul_conj,Complex.ofReal_re]
  rfl

theorem relative_conditional_gram(q:A×B→ℂ)(H:Mat A B)(hh:H.IsHermitian)
    (hb:relativeKPositive 2 (holeProj q) H)
    (v:A×B→ℂ)(hp:IsProduct v)(ho:linf q v=0)
    (z:Ω→A×B→ℂ)(hz:∀x,IsProduct (z x))(zo:∀x,linf q (z x)=0):
    (ses (H*covariance z*H) v v).re≤(ses H v v).re*(H*covariance z).trace.re:=by
  rw [ses_sandwich_cov H hh,←cov_mean_form,Finset.mul_expect]
  exact expect_le_expect (fun x _=>relative_pair_gram q H hh hb v (z x) hp (hz x) ho (zo x))

theorem hermitian_mass_form(H:Matrix K K ℂ)(hh:H.IsHermitian)(v:K→ℂ):
    (ses (H*H) v v).re=mass (H*ᵥv):=by
  rw [←Complex.ofReal_re (mass (H*ᵥv)),←linf_mass,linf_hermitian_adj H hh,Matrix.mulVec_mulVec]
  rfl

theorem relative_BP2_ray_bound(q:A×B→ℂ)(hq:mass q=1)
    (H:Mat A B)(hh:H.IsHermitian)(hs:H*holeProj q=H)
    (hb:relativeKPositive 2 (holeProj q) H)(ht:H.trace.re=1)
    (v:A×B→ℂ)(hp:IsProduct v)(ho:linf q v=0):
    mass (H*ᵥv)≤(ses H v v).re:=by
  let A0:=covariance (scaledChartA q)
  let B0:=covariance (scaledChartB q)
  have sum:A0+B0=holeProj q:=scaledChart_cov_sum q hq
  have a:=relative_conditional_gram q H hh hb v hp ho (scaledChartA q)
    (scaledChartA_product q) (scaledChartA_orthogonal q)
  have b:=relative_conditional_gram q H hh hb v hp ho (scaledChartB q)
    (scaledChartB_product q) (scaledChartB_orthogonal q)
  change (ses (H*A0*H) v v).re≤_*(H*A0).trace.re at a
  change (ses (H*B0*H) v v).re≤_*(H*B0).trace.re at b
  have tr:(H*A0).trace.re+(H*B0).trace.re=1:=by
    rw [←Complex.add_re,←Matrix.trace_add,←Matrix.mul_add,sum,hs,ht]
  have left:(ses (H*A0*H) v v).re+(ses (H*B0*H) v v).re=mass (H*ᵥv):=by
    rw [←Complex.add_re]
    change ((star v ⬝ᵥ((H*A0*H)*ᵥv))+(star v ⬝ᵥ((H*B0*H)*ᵥv))).re=_
    rw [←dotProduct_add,←Matrix.add_mulVec,←Matrix.add_mul,←Matrix.mul_add,sum,hs]
    exact hermitian_mass_form H hh v
  calc
    _=(ses (H*A0*H) v v).re+(ses (H*B0*H) v v).re:=left.symm
    _≤(ses H v v).re*(H*A0).trace.re+(ses H v v).re*(H*B0).trace.re:=add_le_add a b
    _=_:=by rw [←mul_add,tr,mul_one]

theorem relative_BP2_select_ray(q:A×B→ℂ)(hq:mass q=1)
    (H:Mat A B)(hh:H.IsHermitian)(hs:H*holeProj q=H)
    (hb:relativeKPositive 2 (holeProj q) H)(ht:H.trace.re=1):
    ∃v:A×B→ℂ,IsProduct v∧linf q v=0∧0<(ses H v v).re∧
      eFrob H*(ses H v v).re≤mass (H*ᵥv):=by
  let zA:=scaledChartA q
  let zB:=scaledChartB q
  let A0:=covariance zA
  let B0:=covariance zB
  let f(v:A×B→ℂ):ℝ:=(ses H v v).re
  let g(v:A×B→ℂ):ℝ:=mass (H*ᵥv)
  let c:=eFrob H
  have sum:A0+B0=holeProj q:=scaledChart_cov_sum q hq
  have tr:(H*A0).trace.re+(H*B0).trace.re=1:=by
    rw [←Complex.add_re,←Matrix.trace_add,←Matrix.mul_add,sum,hs,ht]
  have hfs:(𝔼 x,f (zA x))+(𝔼 x,f (zB x))=1:=by
    unfold f;rw [cov_mean_form,cov_mean_form];exact tr
  have hs2:H*H*holeProj q=H*H:=by rw [Matrix.mul_assoc,hs]
  have ht2:(H*H).trace.re=c:=by rw [show c=eFrob H from rfl,eFrob,←hsNormSq_sum,hh.eq]
  have hgs:(𝔼 x,g (zA x))+(𝔼 x,g (zB x))=c:=by
    unfold g
    simp_rw [←hermitian_mass_form H hh]
    rw [cov_mean_form,cov_mean_form,←Complex.add_re,←Matrix.trace_add,←Matrix.mul_add,sum,hs2,ht2]
  have fposA(x):0≤f (zA x):=relative_product_form_nonneg q H hb _ (scaledChartA_product q x) (scaledChartA_orthogonal q x)
  have fposB(x):0≤f (zB x):=relative_product_form_nonneg q H hb _ (scaledChartB_product q x) (scaledChartB_orthogonal q x)
  have gfA(x):g (zA x)≤f (zA x):=relative_BP2_ray_bound q hq H hh hs hb ht _ (scaledChartA_product q x) (scaledChartA_orthogonal q x)
  have gfB(x):g (zB x)≤f (zB x):=relative_BP2_ray_bound q hq H hh hs hb ht _ (scaledChartB_product q x) (scaledChartB_orthogonal q x)
  by_contra! hn
  have la(x):g (zA x)≤c*f (zA x):=by
    by_cases p:0<f (zA x)
    · exact (hn _ (scaledChartA_product q x) (scaledChartA_orthogonal q x) p).le
    · have z:f (zA x)=0:=le_antisymm (le_of_not_gt p) (fposA x)
      rw [z,mul_zero];exact (gfA x).trans z.le
  have lb(x):g (zB x)≤c*f (zB x):=by
    by_cases p:0<f (zB x)
    · exact (hn _ (scaledChartB_product q x) (scaledChartB_orthogonal q x) p).le
    · have z:f (zB x)=0:=le_antisymm (le_of_not_gt p) (fposB x)
      rw [z,mul_zero];exact (gfB x).trans z.le
  have ea:(𝔼 x,g (zA x))≤c*(𝔼 x,f (zA x)):=by
    rw [Finset.mul_expect];exact expect_le_expect (fun x _=>la x)
  have eb:(𝔼 x,g (zB x))≤c*(𝔼 x,f (zB x)):=by
    rw [Finset.mul_expect];exact expect_le_expect (fun x _=>lb x)
  have eq:c*(𝔼 x,f (zA x))+c*(𝔼 x,f (zB x))=c:=by rw [←mul_add,hfs,mul_one]
  have ex:(∃x,0<f (zA x))∨∃x,0<f (zB x):=by
    by_contra! nz
    have za:∀x,f (zA x)=0:=fun x=>le_antisymm (nz.1 x) (fposA x)
    have zb:∀x,f (zB x)=0:=fun x=>le_antisymm (nz.2 x) (fposB x)
    simp_rw [za,zb,expect_const_zero,zero_add] at hfs
    norm_num at hfs
  rcases ex with ⟨x,hx⟩|⟨x,hx⟩
  · have sa:(𝔼 y,g (zA y))<c*(𝔼 y,f (zA y)):=by
      rw [Finset.mul_expect]
      exact expect_lt_expect (fun y _=>la y)
        ⟨x,mem_univ _,hn _ (scaledChartA_product q x) (scaledChartA_orthogonal q x) hx⟩
    linarith only [sa,eb,hgs,eq]
  · have sb:(𝔼 y,g (zB y))<c*(𝔼 y,f (zB y)):=by
      rw [Finset.mul_expect]
      exact expect_lt_expect (fun y _=>lb y)
        ⟨x,mem_univ _,hn _ (scaledChartB_product q x) (scaledChartB_orthogonal q x) hx⟩
    linarith only [ea,sb,hgs,eq]

/-- Removing a rank-one dyad from the relative two-block-positive witness
leaves a relative product-positive operator, with trace bounded by the
frame deficit. This holds at product holes as well as entangled holes. -/
theorem relative_residual_rank_one(q:A×B→ℂ)(hq:mass q=1)
    (H:Mat A B)(hh:H.IsHermitian)(hs:H*holeProj q=H)
    (hb:relativeKPositive 2 (holeProj q) H)(ht:H.trace.re=1):
    ∃u:A×B→ℂ,holeProj q*ᵥu=u∧relativeProductPositive q (H-dyad u u)∧
      0≤(H-dyad u u).trace.re∧(H-dyad u u).trace.re≤1-eFrob H:=by
  obtain ⟨v,hp,ho,hf,sel⟩:=relative_BP2_select_ray q hq H hh hs hb ht
  let f:ℝ:=(ses H v v).re
  let u:A×B→ℂ:=((Real.sqrt f:ℝ):ℂ)⁻¹ •(H*ᵥv)
  have fpos:0<f:=hf
  have fsq: (Real.sqrt f)^2=f:=Real.sq_sqrt fpos.le
  have left:holeProj q*H=H:=by
    have t:=congrArg Matrix.conjTranspose hs
    rwa [Matrix.conjTranspose_mul,(holeProj_hermitian q).eq,hh.eq] at t
  have hu:holeProj q*ᵥu=u:=by
    unfold u;rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,left]
  have usq:(‖((Real.sqrt f:ℝ):ℂ)⁻¹‖)^2=f⁻¹:=by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,fsq]
  have um:mass u=mass (H*ᵥv)/f:=by
    rw [←eNorm_sq u,show u=((Real.sqrt f:ℝ):ℂ)⁻¹ •(H*ᵥv) from rfl,
      eNorm_smul,mul_pow,usq,eNorm_sq,div_eq_mul_inv,mul_comm]
  have tr:(H-dyad u u).trace.re=1-mass u:=by
    rw [Matrix.trace_sub,Complex.sub_re,ht,trace_dyad,linf_mass,Complex.ofReal_re]
  have upper:mass u≤1:=by
    rw [um];apply (div_le_iff₀ fpos).2
    rw [one_mul]
    exact relative_BP2_ray_bound q hq H hh hs hb ht v hp ho
  have lower:eFrob H≤mass u:=by
    rw [um];exact (le_div_iff₀ fpos).2 sel
  refine ⟨u,hu,?_,by rw [tr];linarith,by rw [tr];linarith⟩
  intro a b ow
  let w:=prodVec a b
  have cb:=relative_pair_gram q H hh hb v w hp ⟨a,b,rfl⟩ ho ow
  have uq:normSq (linf u w)=normSq (ses H v w)/f:=by
    unfold u
    rw [linf_smul_l,linf_hermitian_adj H hh,Complex.normSq_mul,Complex.normSq_conj,Complex.normSq_inv,
      Complex.normSq_ofReal,←pow_two,fsq,div_eq_mul_inv,mul_comm]
    rfl
  have bound:normSq (linf u w)≤(ses H w w).re:=by
    rw [uq]
    apply (div_le_iff₀ fpos).2
    rw [mul_comm]
    exact cb
  change 0≤(ses (H-dyad u u) w w).re
  have eq:(ses (H-dyad u u) w w).re=(ses H w w).re-(ses (dyad u u) w w).re:=by
    simp [ses,Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]
  rw [eq,dyad_real_form,←linf_conj u w,Complex.normSq_conj]
  exact sub_nonneg.mpr bound

def frameDefect(H A B:Matrix K K ℂ):ℝ:=
  (H*A).trace.re*(H*B).trace.re-(H*A*H*B).trace.re

theorem relative_frame_defect_nonneg(q:A×B→ℂ)(H:Mat A B)(hh:H.IsHermitian)
    (hb:relativeKPositive 2 (holeProj q) H)(z:Ω→A×B→ℂ)(w:Ξ→A×B→ℂ)
    (zp:∀x,IsProduct (z x))(wp:∀x,IsProduct (w x))
    (zo:∀x,linf q (z x)=0)(wo:∀x,linf q (w x)=0):
    0≤frameDefect H (covariance z) (covariance w):=by
  unfold frameDefect
  apply sub_nonneg.mpr
  rw [←cov_mean_form (H*covariance z*H),←cov_mean_form H w,Finset.mul_expect]
  apply expect_le_expect
  intro x _
  have h:=relative_conditional_gram q H hh hb (w x) (wp x) (wo x) z zp zo
  simpa only [mul_comm] using h

theorem frameDefect_add_left(H A B C:Matrix K K ℂ):
    frameDefect H (A+B) C=frameDefect H A C+frameDefect H B C:=by
  unfold frameDefect
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,Complex.add_re];ring
theorem frameDefect_add_right(H A B C:Matrix K K ℂ):
    frameDefect H A (B+C)=frameDefect H A B+frameDefect H A C:=by
  unfold frameDefect
  simp only [Matrix.mul_add,Matrix.trace_add,Complex.add_re];ring

theorem scaled_chart_cross_deficit(q:A×B→ℂ)(hq:mass q=1)
    (H:Mat A B)(hh:H.IsHermitian)(hb:relativeKPositive 2 (holeProj q) H)
    (hs:H*holeProj q=H)(ht:H.trace.re=1):
    0≤frameDefect H (covariance (scaledChartA q)) (covariance (scaledChartB q))∧
      frameDefect H (covariance (scaledChartA q)) (covariance (scaledChartB q))≤1-eFrob H:=by
  let A0:=covariance (scaledChartA q)
  let B0:=covariance (scaledChartB q)
  have hAA:=relative_frame_defect_nonneg q H hh hb _ _ (scaledChartA_product q) (scaledChartA_product q)
    (scaledChartA_orthogonal q) (scaledChartA_orthogonal q)
  have hAB:=relative_frame_defect_nonneg q H hh hb _ _ (scaledChartA_product q) (scaledChartB_product q)
    (scaledChartA_orthogonal q) (scaledChartB_orthogonal q)
  have hBA:=relative_frame_defect_nonneg q H hh hb _ _ (scaledChartB_product q) (scaledChartA_product q)
    (scaledChartB_orthogonal q) (scaledChartA_orthogonal q)
  have hBB:=relative_frame_defect_nonneg q H hh hb _ _ (scaledChartB_product q) (scaledChartB_product q)
    (scaledChartB_orthogonal q) (scaledChartB_orthogonal q)
  change 0≤frameDefect H A0 A0 at hAA
  change 0≤frameDefect H A0 B0 at hAB
  change 0≤frameDefect H B0 A0 at hBA
  change 0≤frameDefect H B0 B0 at hBB
  have hsum:A0+B0=holeProj q:=scaledChart_cov_sum q hq
  have total:frameDefect H A0 A0+frameDefect H A0 B0+
      (frameDefect H B0 A0+frameDefect H B0 B0)=1-eFrob H:=by
    rw [←frameDefect_add_right,←frameDefect_add_right,←frameDefect_add_left,hsum]
    unfold frameDefect
    rw [hs,ht,one_mul,Matrix.mul_assoc H H (holeProj q),hs]
    rw [eFrob,←hsNormSq_sum,hh.eq]
  exact ⟨hAB,by change frameDefect H A0 B0≤1-eFrob H;linarith only [total,hAA,hBA,hBB]⟩

end
end SchmidtCollar
#print axioms SchmidtCollar.relative_residual_rank_one
#print axioms SchmidtCollar.scaled_chart_cross_deficit

