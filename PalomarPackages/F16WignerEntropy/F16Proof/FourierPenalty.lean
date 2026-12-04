module
public import F16Proof.ShiftGeometry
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

theorem indicator_inner (S:Set (Phase m))(hs:MeasurableSet S)(hfinite:ν S≠⊤):
    (inner ℂ (indLp S hs hfinite) (symU m (indLp S hs hfinite))).re =
      ∫ z in S,indicatorFourier S z:=by
  let v:=indLp S hs hfinite
  let u:=symU m v
  let H:=symFourierInt m (indC S)
  have hv : v=ᵐ[ν] indC S:=(indC_memLp S hs hfinite).coeFn_toLp
  have hu : u=ᵐ[ν] H:=symU_ae (indC_integrable S hs hfinite) (indC_memLp S hs hfinite)
  have hHm:MemLp H 2 ν:=MemLp.ae_eq hu (Lp.memLp u)
  have hI:Integrable (fun z=>indC S z*H z) ν:=
    (indC_memLp S hs hfinite).integrable_mul hHm
  have he : inner ℂ v u=∫ z,indC S z*H z:=by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv,hu] with z hz ht
    rw [hz,ht,RCLike.inner_apply']
    by_cases hz':z∈S <;> simp [indC,hz']
  change (inner ℂ v u).re=_
  rw [he]
  change Complex.reCLM (∫ z,indC S z*H z)=_
  rw [←Complex.reCLM.integral_comp_comm hI,←integral_indicator hs]
  apply integral_congr_ae
  exact Eventually.of_forall fun z=>by
    by_cases hz:z∈S <;> simp [Function.comp_def,indC,hz,indicatorFourier,H]

theorem indicator_penalty (S:Set (Phase m))(hs:MeasurableSet S)(hfinite:ν S≠⊤)
    (hr:0<(ν S).toReal):
    ‖indLp S hs hfinite-symU m (indLp S hs hfinite)‖^2=
        2*(ν S).toReal*(1-overlap S):=by
  rw [norm_sub_sq (𝕜:=ℂ),(symU m).norm_map,indLp_sq]
  change (ν S).toReal-2*(inner ℂ (indLp S hs hfinite) (symU m (indLp S hs hfinite))).re+(ν S).toReal=_
  rw [indicator_inner,overlap]
  field_simp [hr.ne'];ring

theorem real_to_complex_memLp {f:Phase m→ℝ}(hf:MemLp f 2 ν):
    MemLp (fun z=>(f z:ℂ)) 2 ν:=
  hf.congr_norm (Complex.continuous_ofReal.measurable.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simp)

theorem real_to_complex_integrable {f:Phase m→ℝ}(hf:Integrable f ν):
    Integrable (fun z=>(f z:ℂ)) ν:=
  hf.congr' (Complex.continuous_ofReal.measurable.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simp)

theorem pure_pair_complex_memLp (ρ:DensitySpectrum m)(i:ℕ)(h:Phase m):
    MemLp (fun z=>(shiftedPair (pureAmp (ρ.wave i)) h z:ℂ)) 2 ν:=
  real_to_complex_memLp (shiftedPair_memLp (pureAmp_measurable (ρ.wave_meas i))
    (pureAmp_memLp ρ i) 1 (by norm_num)
    (pureAmp_abs_bound (ρ.wave_mem i) (ρ.wave_sq i)) h)

theorem flat_pair_complex_memLp (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hL:0<flatL ρ)(h:Phase m):
    MemLp (fun z=>(shiftedPair (flatQ ρ) h z:ℂ)) 2 ν:=
  real_to_complex_memLp (shiftedPair_memLp (measurable_const.mul (indR_meas _ (flatSet_measurable ρ)))
    (flatQ_memLp ρ hρ) _ (by positivity) (flatQ_bound ρ hL) h)

theorem pure_pair_fixed (ρ:DensitySpectrum m)(i:ℕ)(h:Phase m):
    symU m ((pure_pair_complex_memLp ρ i h).toLp
      (fun z=>(shiftedPair (pureAmp (ρ.wave i)) h z:ℂ)))=
      (pure_pair_complex_memLp ρ i h).toLp (fun z=>(shiftedPair (pureAmp (ρ.wave i)) h z:ℂ)):=by
  apply symU_fixed (real_to_complex_integrable (shiftedPair_integrable (pureAmp_memLp ρ i) h))
  have hre(z:Phase m):amp (ρ.wave i) (ρ.wave i) z=(pureAmp (ρ.wave i) z:ℂ):=by
    apply Complex.ext
    · rfl
    · simp [amp_self_real]
  have hEq : (fun z=>(shiftedPair (pureAmp (ρ.wave i)) h z:ℂ))=
      shiftedPureProduct (ρ.wave i) (-h):=by
    funext z
    unfold shiftedPureProduct shiftedPair
    simp only [hre,Complex.ofReal_mul,sub_neg_eq_add]
    rw [show h-z= -z+h by abel]
  intro z
  rw [hEq]
  exact (shifted_pure_symmetry (ρ.wave_meas i) (ρ.wave_mem i) (-h) z).trans (congrFun hEq z).symm

theorem flat_pair_scaled (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hL:0<flatL ρ)(h:Phase m):
    (flat_pair_complex_memLp ρ hρ hL h).toLp (fun z=>(shiftedPair (flatQ ρ) h z:ℂ)) =
      ((flatL ρ)⁻¹:ℝ) • indLp (shiftSet ρ h) (shiftSet_measurable ρ h) (shiftSet_finite ρ hρ h):=by
  apply Lp.ext
  let v:=indLp (shiftSet ρ h) (shiftSet_measurable ρ h) (shiftSet_finite ρ hρ h)
  filter_upwards [(flat_pair_complex_memLp ρ hρ hL h).coeFn_toLp,
    (indC_memLp (shiftSet ρ h) (shiftSet_measurable ρ h) (shiftSet_finite ρ hρ h)).coeFn_toLp,
    Lp.coeFn_smul ((flatL ρ)⁻¹:ℝ) v] with z hz hv hs
  rw [hz,hs]
  change (shiftedPair (flatQ ρ) h z:ℂ)=((flatL ρ)⁻¹:ℝ) • v z
  rw [show v z=indC (shiftSet ρ h) z from hv,flat_shift_indicator ρ hL]
  by_cases hz':z∈shiftSet ρ h <;> simp [indR,indC,hz',Complex.real_smul]

/-- Shifted flat product penalty from the true physical Fourier involution. -/
theorem shift_penalty (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ)(hL:0<flatL ρ)
    (r0 g0:ℝ)(hr0:0≤r0)(hg0:0≤g0)
    (hg0sq:g0^2=(r0^2+r0/M m)/2)
    (h:Phase m)(hr:shiftSize ρ h≤r0):
    (1-g0)/2*shiftFlatEnergy ρ h≤shiftError ρ i h:=by
  let S:=shiftSet ρ h
  let r:ℝ:=(ν S).toReal
  have hr_eq:r=shiftSize ρ h:=shiftSize_eq ρ h
  have hrp:0≤r:=ENNReal.toReal_nonneg
  have hF0:0≤shiftError ρ i h:=integral_nonneg fun _=>sq_nonneg _
  by_cases hrzero:r=0
  · rw [shiftFlatEnergy_eq ρ hL,←hr_eq,hrzero,mul_zero,mul_zero]
    exact hF0
  have hp:0<r:=lt_of_le_of_ne hrp (Ne.symm hrzero)
  let v:=indLp S (shiftSet_measurable ρ h) (shiftSet_finite ρ hρ h)
  let f:= (pure_pair_complex_memLp ρ i h).toLp (fun z=>(shiftedPair (pureAmp (ρ.wave i)) h z:ℂ))
  let c:= (flat_pair_complex_memLp ρ hρ hL h).toLp (fun z=>(shiftedPair (flatQ ρ) h z:ℂ))
  let U:=symU m
  have hc:c=((flatL ρ)⁻¹:ℝ) • v:=flat_pair_scaled ρ hρ hL h
  have hfix:U f=f:=pure_pair_fixed ρ i h
  have hd:‖f-c‖^2=shiftError ρ i h:=by
    have hAE : (f-c:PhaseL2 m)=ᵐ[ν] fun z=>
        ((shiftedPair (pureAmp (ρ.wave i)) h z-shiftedPair (flatQ ρ) h z:ℝ):ℂ):=by
      filter_upwards [Lp.coeFn_sub f c,(pure_pair_complex_memLp ρ i h).coeFn_toLp,
        (flat_pair_complex_memLp ρ hρ hL h).coeFn_toLp] with z hz hf hc'
      rw [hz]
      change f z-c z=_
      rw [hf,hc',Complex.ofReal_sub]
    have hmem : MemLp (fun z=>((shiftedPair (pureAmp (ρ.wave i)) h z-shiftedPair (flatQ ρ) h z:ℝ):ℂ)) 2 ν:=
      MemLp.ae_eq hAE (Lp.memLp _)
    rw [complex_lp_normSq_ae _ hmem hAE]
    unfold shiftError
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hg:=overlap_square_bound S (shiftSet_measurable ρ h) (shiftSet_finite ρ hρ h) hp
  have hrl : r≤r0:=hr_eq ▸ hr
  have hM:=M_pos m
  have hh1:r^2≤r0^2:=(sq_le_sq₀ hrp hr0).mpr hrl
  have hh2:r/M m≤r0/M m:=div_le_div_of_nonneg_right hrl hM.le
  have hg_sq:(overlap S)^2≤g0^2:=by change (overlap S)^2≤(r^2+r/M m)/2 at hg;rw [hg0sq];linarith
  have hg' : overlap S≤g0:=by
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) hg0).mp (by simpa [sq_abs] using hg_sq))
  have hnorm : ‖c-U c‖^2= ((flatL ρ)⁻¹)^2*(2*r*(1-overlap S)):=by
    rw [hc]
    have hmap:U (((flatL ρ)⁻¹:ℝ) • v)=((flatL ρ)⁻¹:ℝ) • U v:=by
      change U ((↑((flatL ρ)⁻¹):ℂ) • v)=_
      rw [map_smul]
      exact (RCLike.real_smul_eq_coe_smul (K:=ℂ) ((flatL ρ)⁻¹) (U v)).symm
    rw [hmap,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
      mul_pow,indicator_penalty S (shiftSet_measurable ρ h) (shiftSet_finite ρ hρ h) hp]
  have htri:‖c-U c‖≤2*‖f-c‖:=by
    have hh:=norm_add_le (c-f) (U f-U c)
    rw [hfix] at hh
    have he:c-f+(f-U c)=c-U c:=by abel
    rw [he] at hh
    have hn:‖f-U c‖=‖f-c‖:=by
      calc
        _ = ‖U f-U c‖ :=by rw [hfix]
        _ = ‖U (f-c)‖ :=by rw [map_sub]
        _ = _ :=U.norm_map _
    rw [hn,norm_sub_rev c f] at hh
    linarith
  have hsq:‖c-U c‖^2≤4*‖f-c‖^2:=by
    have he:‖c-U c‖^2≤(2*‖f-c‖)^2:=(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
    nlinarith
  rw [hnorm,hd] at hsq
  have h' := mul_le_mul_of_nonneg_left (show 2*r*(1-g0)≤2*r*(1-overlap S) by
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (show 0≤((flatL ρ)⁻¹)^2 by positivity)
  rw [shiftFlatEnergy_eq ρ hL,←hr_eq]
  linarith

end
end F16
