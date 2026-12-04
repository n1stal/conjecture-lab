module
public import F16Proof.FlatRounding
@[expose] public section
namespace F16
noncomputable section
open MeasureTheory Filter Set Complex
open scoped ENNReal BigOperators RealInnerProductSpace ComplexInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {m:ℕ}
local notation "ν" => (volume : Measure (Phase m))

theorem real_lp_normSq_ae (v:RealPhaseLp m){f:Phase m→ℝ}(he:v=ᵐ[ν] f):
    ‖v‖^2=∫ z,(f z)^2:=by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz,pow_two]
  simp [RCLike.inner_apply',pow_two]

theorem flatU_memLp (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    MemLp (flatU ρ) 2 ν:=(flatIndicator_memLp ρ hρ).const_mul _
theorem flatQ_memLp (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    MemLp (flatQ ρ) 2 ν:=(flatIndicator_memLp ρ hρ).const_mul _

def flatProb (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hL:0<flatL ρ):ProbabilityDensity m where
  fn:=flatU ρ
  nonneg z:=mul_nonneg (inv_nonneg.mpr hL.le) (indR_nonneg _ z)
  measurable:=measurable_const.mul (indR_meas _ (flatSet_measurable ρ))
  integrable:=(flatIndicator_integrable ρ hρ).const_mul _
  mass:=by unfold flatU;rw [integral_const_mul,flatIndicator_mass,inv_mul_cancel₀ hL.ne']

def flatPLp (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):RealPhaseLp m:=
  (flatP_memLp ρ hρ).toLp (flatP ρ)
def flatQLp (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):RealPhaseLp m:=
  (flatQ_memLp ρ hρ).toLp (flatQ ρ)

theorem flatQ_sq (ρ:DensitySpectrum m)(hL:0<flatL ρ)(z:Phase m):
    (flatQ ρ z)^2=flatU ρ z:=by
  unfold flatQ flatU
  rw [mul_pow,indR_sq,inv_pow,Real.sq_sqrt hL.le]

theorem flatQLp_norm (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hL:0<flatL ρ):
    ‖flatQLp ρ hρ‖=1:=by
  have h:=real_lp_normSq_ae (flatQLp ρ hρ) ((flatQ_memLp ρ hρ).coeFn_toLp)
  simp_rw [flatQ_sq ρ hL] at h
  have hh: (∫ z,flatU ρ z)=1:=(flatProb ρ hρ hL).mass
  rw [hh] at h
  nlinarith [norm_nonneg (flatQLp ρ hρ)]

theorem flat_scaling_Lp (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hL:0<flatL ρ):
    flatPLp ρ hρ=(coeffC ρ*Real.sqrt (flatL ρ)) • flatQLp ρ hρ:=by
  apply Lp.ext
  filter_upwards [(flatP_memLp ρ hρ).coeFn_toLp,(flatQ_memLp ρ hρ).coeFn_toLp,
    Lp.coeFn_smul (coeffC ρ*Real.sqrt (flatL ρ)) (flatQLp ρ hρ)] with z hp hq hs
  change flatPLp ρ hρ z=((coeffC ρ*Real.sqrt (flatL ρ)) • flatQLp ρ hρ:RealPhaseLp m) z
  rw [show flatPLp ρ hρ z=flatP ρ z from hp,hs]
  change flatP ρ z=(coeffC ρ*Real.sqrt (flatL ρ))*flatQLp ρ hρ z
  rw [show flatQLp ρ hρ z=flatQ ρ z from hq]
  unfold flatP flatQ
  field_simp [Real.sqrt_ne_zero'.mpr hL]
  <;> ring

def epsRound (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ):ℝ:=
  ‖pureLp ρ i-flatPLp ρ hρ‖
def etaRound (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ):ℝ:=
  ‖pureLp ρ i-flatQLp ρ hρ‖^2

theorem eps_bound (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ)(hi:purity ρ≤ρ.weight i)
    (δ:ℝ)(hδ:0≤δ)(hk:Integrable (klProfile ρ) ν)(hb:(∫ z,klProfile ρ z)≤δ)
    (ht:1-δ≤purity ρ):
    epsRound ρ hρ i≤Real.sqrt ((8/3)*δ)+Real.sqrt 2*δ:=by
  have hA:=near_pure_error ρ i hi
  have hB:=flat_l2_deviation ρ hρ δ hδ hk hb
  have hLp:‖mixedLp ρ-flatPLp ρ hρ‖^2=∫ z,(B ρ z-flatP ρ z)^2:=by
    apply real_lp_normSq_ae
    filter_upwards [Lp.coeFn_sub (mixedLp ρ) (flatPLp ρ hρ),
      mixedLp_ae ρ,(flatP_memLp ρ hρ).coeFn_toLp] with z hz hb hp
    change (mixedLp ρ-flatPLp ρ hρ:RealPhaseLp m) z=_
    rw [hz]
    change mixedLp ρ z-flatPLp ρ hρ z=_
    rw [hb,show flatPLp ρ hρ z=flatP ρ z from hp]
  have hN:‖mixedLp ρ-flatPLp ρ hρ‖≤Real.sqrt ((8/3)*δ):=by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [hLp,Real.sq_sqrt (by positivity)]
    exact hB
  have htri:=norm_sub_le (pureLp ρ i) (flatPLp ρ hρ)
  have ht' : ‖pureLp ρ i-flatPLp ρ hρ‖≤
      ‖pureLp ρ i-mixedLp ρ‖+‖mixedLp ρ-flatPLp ρ hρ‖:=by
    simpa only [sub_add_sub_cancel] using norm_add_le
      (pureLp ρ i-mixedLp ρ) (mixedLp ρ-flatPLp ρ hρ)
  have hη:=mul_le_mul_of_nonneg_left (show 1-purity ρ≤δ by linarith) (Real.sqrt_nonneg 2)
  unfold epsRound
  linarith

theorem eta_bound (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ)
    (hL:0<flatL ρ)(he:epsRound ρ hρ i<1):
    etaRound ρ hρ i≤(epsRound ρ hρ i)^2/(1-epsRound ρ hρ i):=by
  let a:=coeffC ρ*Real.sqrt (flatL ρ)
  let A:=pureLp ρ i
  let Q:=flatQLp ρ hρ
  have ha:0<a:=mul_pos (c_pos ρ) (Real.sqrt_pos.2 hL)
  have hA:‖A‖=1:=pureLp_norm ρ i
  have hQ:‖Q‖=1:=flatQLp_norm ρ hρ hL
  have hP:flatPLp ρ hρ=a • Q:=flat_scaling_Lp ρ hρ hL
  have hN:‖flatPLp ρ hρ‖=a:=by rw [hP,norm_smul,Real.norm_of_nonneg ha.le,hQ,mul_one]
  have hEq : (a-1)^2+a*etaRound ρ hρ i=(epsRound ρ hρ i)^2:=by
    unfold epsRound etaRound
    change (a-1)^2+a*‖A-Q‖^2=‖A-flatPLp ρ hρ‖^2
    rw [hP,norm_sub_sq_real,norm_sub_sq_real,inner_smul_right,norm_smul,hA,hQ,
      Real.norm_of_nonneg ha.le,mul_one]
    ring
  have hta:1-epsRound ρ hρ i≤a:=by
    have hh:=norm_le_norm_sub_add A (flatPLp ρ hρ)
    change ‖A‖≤epsRound ρ hρ i+‖flatPLp ρ hρ‖ at hh
    rw [hA,hN] at hh
    linarith
  exact normalized_error_bound a (epsRound ρ hρ i) (etaRound ρ hρ i) hta
    (norm_nonneg _) he (sq_nonneg _) hEq.le

theorem flat_P_to_U_TV (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hL:0<flatL ρ):
    TV (probP ρ hρ).fn (flatProb ρ hρ hL).fn≤
      (roundingD ρ+|flatZ ρ-1|)/2 :=by
  let a(z:Phase m):ℝ:=flatP ρ z/M m
  have ha:Integrable a ν:=(flatP_integrable ρ hρ).div_const _
  have hP : Integrable (densityP ρ) ν:= (probP ρ hρ).integrable
  have hU:Integrable (flatU ρ) ν:=(flatProb ρ hρ hL).integrable
  have hpt(z:Phase m): |densityP ρ z-flatU ρ z|≤|densityP ρ z-a z|+|a z-flatU ρ z|:=by
    simpa [sub_add_sub_cancel] using abs_add_le (densityP ρ z-a z) (a z-flatU ρ z)
  have h1:Integrable (fun z=>|densityP ρ z-a z|) ν:=(hP.sub ha).abs
  have h2:Integrable (fun z=>|a z-flatU ρ z|) ν:=(ha.sub hU).abs
  have h3:Integrable (fun z=>|densityP ρ z-flatU ρ z|) ν:=(hP.sub hU).abs
  have hh:=integral_mono h3 (h1.add h2) hpt
  change (∫ z,|densityP ρ z-flatU ρ z|)≤∫ z,|densityP ρ z-a z|+|a z-flatU ρ z| at hh
  rw [integral_add h1 h2] at hh
  have he : (∫ z,|a z-flatU ρ z|)=|flatZ ρ-1|:=by
    have he' (z:Phase m):a z-flatU ρ z=(flatZ ρ-1)*(flatU ρ z):=by
      unfold a flatP flatU flatZ coeffK coeffC
      field_simp [hL.ne',M_ne_zero m]
      <;> ring
    have he'' : (fun z=>|a z-flatU ρ z|)=fun z=>|flatZ ρ-1| * flatU ρ z:=by
      funext z
      have hn:0≤flatU ρ z:=(flatProb ρ hρ hL).nonneg z
      rw [he',abs_mul,abs_of_nonneg hn]
    rw [he'',integral_const_mul,show (∫ z,flatU ρ z)=1 from (flatProb ρ hρ hL).mass,mul_one]
  rw [he] at hh
  unfold TV roundingD
  change (1/2)*(∫ z,|densityP ρ z-flatU ρ z|)≤_
  linarith

theorem pure_square_to_U_TV (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ)(hL:0<flatL ρ):
    TV (pureSquareProb ρ i).fn (flatProb ρ hρ hL).fn≤Real.sqrt (etaRound ρ hρ i):=by
  let A:=pureLp ρ i
  let Q:=flatQLp ρ hρ
  let a:=pureAmp (ρ.wave i)
  let q:=flatQ ρ
  have hsub : MemLp (fun z=>a z-q z) (ENNReal.ofReal 2) ν:=by
    rw [ENNReal.ofReal_ofNat]
    exact (pureAmp_memLp ρ i).sub (flatQ_memLp ρ hρ)
  have hadd : MemLp (fun z=>a z+q z) (ENNReal.ofReal 2) ν:=by
    rw [ENNReal.ofReal_ofNat]
    exact (pureAmp_memLp ρ i).add (flatQ_memLp ρ hρ)
  have h:=integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hsub hadd
  have hsub' : (∫ z,(a z-q z)^2)=‖A-Q‖^2:=by
    symm;apply real_lp_normSq_ae
    filter_upwards [Lp.coeFn_sub A Q,(pureAmp_memLp ρ i).coeFn_toLp,
      (flatQ_memLp ρ hρ).coeFn_toLp] with z hz ha hq
    rw [hz]
    change A z-Q z=_
    rw [show A z=a z from ha,show Q z=q z from hq]
  have hadd' : (∫ z,(a z+q z)^2)=‖A+Q‖^2:=by
    symm;apply real_lp_normSq_ae
    filter_upwards [Lp.coeFn_add A Q,(pureAmp_memLp ρ i).coeFn_toLp,
      (flatQ_memLp ρ hρ).coeFn_toLp] with z hz ha hq
    rw [hz]
    change A z+Q z=_
    rw [show A z=a z from ha,show Q z=q z from hq]
  simp only [Real.norm_eq_abs,Real.rpow_two,←Real.sqrt_eq_rpow,sq_abs] at h
  rw [hsub',hadd',Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (norm_nonneg _)] at h
  have ht: ‖A+Q‖≤2:=by
    have hh:=norm_add_le A Q
    rw [show ‖A‖=1 from pureLp_norm ρ i,show ‖Q‖=1 from flatQLp_norm ρ hρ hL] at hh
    linarith
  have hmul:=mul_le_mul_of_nonneg_left ht (norm_nonneg (A-Q))
  unfold TV
  change (1/2)*(∫ z,|a z^2-flatU ρ z|)≤_
  have he : (fun z=>|a z^2-flatU ρ z|)=fun z=>|a z-q z| * |a z+q z|:=by
    funext z
    rw [←flatQ_sq ρ hL,←abs_mul]
    change |a z^2-q z^2|=|(a z-q z)*(a z+q z)|
    congr 1;ring
  rw [he]
  unfold etaRound
  change _≤Real.sqrt (‖A-Q‖^2)
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  linarith

theorem mean_flat_TV (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ)(hi:purity ρ≤ρ.weight i)
    (hL:0<flatL ρ)(δ:ℝ)(ht:1-δ≤purity ρ):
    TV (averageProb (flatProb ρ hρ hL) (flatU_memLp ρ hρ)).fn
      (flatProb ρ hρ hL).fn≤
      roundingD ρ+|flatZ ρ-1|+2*δ+Real.sqrt (etaRound ρ hρ i):=by
  let p:=probP ρ hρ
  let u:=flatProb ρ hρ hL
  let a:=pureSquareProb ρ i
  let tp:=averageProb p (probP_memLp ρ hρ)
  let tu:=averageProb u (flatU_memLp ρ hρ)
  have h1:=mean_TV_contraction u p (flatU_memLp ρ hρ) (probP_memLp ρ hρ)
  rw [TV_symm u.fn p.fn] at h1
  have h2:=mean_pure_TV ρ hρ i hi
  have h3:=pure_square_to_U_TV ρ hρ i hL
  have h4:=flat_P_to_U_TV ρ hρ hL
  have h5:=TV_triangle tu tp u
  have h6:=TV_triangle tp a u
  change TV tu.fn u.fn≤_
  linarith

end
end F16
