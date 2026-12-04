module
public import F16Proof.MassTV
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
@[expose] public section
/-! Fourier overlap penalty for literal phase-space indicators. The double
angle proof uses only the actual unitary transform and real Cauchy–Schwarz. -/
namespace F16
noncomputable section
open MeasureTheory Complex Filter Set FourierTransform
open scoped ENNReal RealInnerProductSpace ComplexInnerProductSpace FourierTransform BigOperators
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {m:ℕ}
local notation "ν" => (volume : Measure (Phase m))

def symU (m:ℕ):PhaseL2 m→ₗᵢ[ℂ]PhaseL2 m :=
  (Lp.compMeasurePreservingₗᵢ ℂ (symplecticJ m) (symplecticJ m).measurePreserving).comp
    (Lp.fourierTransformₗᵢ (Phase m) ℂ).toLinearIsometry

theorem symU_eq (f:PhaseL2 m):symU m f=symFourierLp m f:=rfl

theorem symU_ae {f:Phase m→ℂ}(h1:Integrable f ν)(h2:MemLp f 2 ν):
    symU m (h2.toLp f)=ᵐ[ν] symFourierInt m f :=by
  have h := fourier_integral_eq_L2 h1 h2
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (𝓕 (h2.toLp f):PhaseL2 m) (symplecticJ m).measurePreserving,
    (symplecticJ m).measurePreserving.quasiMeasurePreserving.ae h] with z hz ht
  change symFourierLp m (h2.toLp f) z=symFourierInt m f z
  rw [symFourierInt_eq]
  exact hz.trans ht.symm

theorem complex_lp_normSq {f:Phase m→ℂ}(hf:MemLp f 2 ν):
    ‖hf.toLp f‖^2=∫ z,‖f z‖^2:=by
  let v:=hf.toLp f
  have h := congrArg Complex.re (show inner ℂ v v=(‖v‖^2:ℂ) from inner_self_eq_norm_sq_to_K v)
  rw [MeasureTheory.L2.inner_def] at h
  have he : (∫ z:Phase m,inner ℂ (v z) (v z))=(↑(∫ z:Phase m,‖f z‖^2):ℂ):=by
    rw [←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with z hz
    rw [show v z=f z from hz,inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [he] at h
  have hnorm:((‖v‖:ℂ)^2).re=‖v‖^2:=by
    rw [←Complex.ofReal_pow]
    rfl
  rw [Complex.ofReal_re,hnorm] at h
  exact h.symm

theorem complex_lp_normSq_ae (v:PhaseL2 m){f:Phase m→ℂ}(hf:MemLp f 2 ν)
    (he:v=ᵐ[ν] f):‖v‖^2=∫ z,‖f z‖^2:=by
  have hv:v=hf.toLp f:=Lp.ext (he.trans hf.coeFn_toLp.symm)
  rw [hv,complex_lp_normSq]

theorem symU_fixed {f:Phase m→ℂ}(h1:Integrable f ν)(h2:MemLp f 2 ν)
    (h:∀ z,symFourierInt m f z=f z):
    symU m (h2.toLp f)=h2.toLp f :=
  Lp.ext ((symU_ae h1 h2).trans (show symFourierInt m f=ᵐ[ν] (h2.toLp f) from
    (show symFourierInt m f=ᵐ[ν] f from Eventually.of_forall h).trans h2.coeFn_toLp.symm))

def indR (S:Set (Phase m))(z:Phase m):ℝ:=S.indicator (fun _=>1) z
def indC (S:Set (Phase m))(z:Phase m):ℂ:=S.indicator (fun _=>1) z

theorem indR_meas (S:Set (Phase m))(hS:MeasurableSet S):Measurable (indR S):=
  measurable_const.indicator hS
theorem indC_meas (S:Set (Phase m))(hS:MeasurableSet S):Measurable (indC S):=
  measurable_const.indicator hS

theorem indC_memLp (S:Set (Phase m))(hs:MeasurableSet S)(hfinite:ν S≠⊤):
    MemLp (indC S) 2 ν:=
  memLp_indicator_const 2 hs.nullMeasurableSet 1 (Or.inr hfinite)

theorem indC_integrable (S:Set (Phase m))(hs:MeasurableSet S)(hfinite:ν S≠⊤):
    Integrable (indC S) ν:=
  integrable_indicator_iff hs |>.mpr (integrableOn_const hfinite)

def indLp (S:Set (Phase m))(hs:MeasurableSet S)(hfinite:ν S≠⊤):PhaseL2 m :=
  (indC_memLp S hs hfinite).toLp (indC S)

theorem indLp_sq (S:Set (Phase m))(hs:MeasurableSet S)(hfinite:ν S≠⊤):
    ‖indLp S hs hfinite‖^2=(ν S).toReal:=by
  rw [indLp,complex_lp_normSq]
  have he(z:Phase m):‖indC S z‖^2=indR S z:=by
    by_cases h:z∈S <;> simp [indC,indR,h]
  simp_rw [he,indR]
  exact integral_indicator_one hs

def kernelAngle (z w:Phase m):ℝ :=
  2*Real.pi*(inner ℝ z.fst w.snd-inner ℝ z.snd w.fst)
def indicatorFourier (S:Set (Phase m))(z:Phase m):ℝ :=
  (symFourierInt m (indC S) z).re

theorem indicatorFourier_cos (S:Set (Phase m))(hs:MeasurableSet S)(hfinite:ν S≠⊤)(z:Phase m):
    indicatorFourier S z=∫ w in S,Real.cos (kernelAngle z w) :=by
  unfold indicatorFourier symFourierInt
  have h1:Integrable
    (fun w:Phase m=>Complex.exp ((kernelAngle z w:ℝ)*Complex.I)*indC S w) ν:=by
    apply (indC_integrable S hs hfinite).congr'
    · exact ((show Continuous (fun w:Phase m=>Complex.exp ((kernelAngle z w:ℝ)*Complex.I)) by
        unfold kernelAngle;fun_prop).aestronglyMeasurable.mul (indC_meas S hs).aestronglyMeasurable)
    · exact Eventually.of_forall fun w=>by simp [norm_mul,Complex.norm_exp,Complex.mul_re]
  change (∫ w:Phase m,Complex.exp ((kernelAngle z w:ℝ)*Complex.I)*indC S w).re=_
  change Complex.reCLM (∫ w:Phase m,Complex.exp ((kernelAngle z w:ℝ)*Complex.I)*indC S w)=_
  rw [←Complex.reCLM.integral_comp_comm h1,←integral_indicator hs]
  apply integral_congr_ae
  exact Eventually.of_forall fun w=>by
    by_cases hw:w∈S <;> simp [Function.comp_def,indC,hw,Complex.exp_ofReal_mul_I_re]

theorem indicatorFourier_memSq (S:Set (Phase m))(hs:MeasurableSet S)(hfinite:ν S≠⊤):
    Integrable (fun z=>(indicatorFourier S z)^2) ν ∧
      (∫ z,(indicatorFourier S z)^2)≤(ν S).toReal:=by
  have hAE:=symU_ae (indC_integrable S hs hfinite) (indC_memLp S hs hfinite)
  have hm : MemLp (symFourierInt m (indC S)) 2 ν:=
    MemLp.ae_eq hAE (Lp.memLp _)
  have hr:MemLp (indicatorFourier S) 2 ν:=hm.re
  have hI:= (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hR:Integrable (fun z=>(indicatorFourier S z)^2) ν:=by
    simpa [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm hr.aestronglyMeasurable).mp hr
  refine ⟨hR,?_⟩
  calc
    _ ≤ ∫ z,‖symFourierInt m (indC S) z‖^2 := integral_mono hR hI (by
      intro z
      unfold indicatorFourier
      have hh:= (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm (symFourierInt m (indC S) z))
      simpa [sq_abs] using hh)
    _ = ‖symU m (indLp S hs hfinite)‖^2 :=
      (complex_lp_normSq_ae _ hm hAE).symm
    _ = _ := by rw [(symU m).norm_map,indLp_sq]

theorem indicatorFourier_meas (S:Set (Phase m))(hs:MeasurableSet S)(hfinite:ν S≠⊤):
    Measurable (indicatorFourier S) :=by
  unfold indicatorFourier
  apply Complex.continuous_re.measurable.comp
  have hc : Continuous (𝓕 (indC S)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (indC_integrable S hs hfinite)
  have he : symFourierInt m (indC S)=𝓕 (indC S) ∘ symplecticJ m:=funext (symFourierInt_eq m (indC S))
  rw [he]
  exact (hc.comp (symplecticJ m).continuous).measurable

/-- Scalar Cauchy--Schwarz on a finite-measure set, with no probability
normalization assumption. -/
theorem set_integral_sq_le (S:Set (Phase m))(hs:MeasurableSet S)(hf:MemLp f 2 (Measure.restrict ν S))
    (hfinite:ν S≠⊤):
    (∫ z in S,f z)^2 ≤ (ν S).toReal*(∫ z in S,(f z)^2) :=by
  letI : IsFiniteMeasure (Measure.restrict ν S) :=
    ⟨by simpa only [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] using
      lt_top_iff_ne_top.mpr hfinite⟩
  have h1:MemLp (fun _:Phase m=>(1:ℝ)) (ENNReal.ofReal 2) (Measure.restrict ν S):=
    memLp_const 1
  have h2:MemLp f (ENNReal.ofReal 2) (Measure.restrict ν S):=by simpa using hf
  have hI:Integrable f (Measure.restrict ν S):=hf.integrable (by norm_num)
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h1 h2
  simp only [norm_one,one_mul,Real.rpow_two,←Real.sqrt_eq_rpow,one_pow,integral_const,
    smul_eq_mul,mul_one,Real.norm_eq_abs,sq_abs] at h
  have habs:=norm_integral_le_integral_norm f (μ:=Measure.restrict ν S)
  rw [Real.norm_eq_abs] at habs
  have hr:0≤∫ z in S,(f z)^2:=integral_nonneg fun _=>sq_nonneg _
  have hL:|∫ z in S,f z| ≤ Real.sqrt ((ν S).toReal)*Real.sqrt (∫ z in S,(f z)^2):=by
    apply habs.trans
    simpa [Real.norm_eq_abs,measureReal_def,Measure.restrict_apply MeasurableSet.univ] using h
  have hp := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hL
  rwa [sq_abs,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg,Real.sq_sqrt hr] at hp

def overlap (S:Set (Phase m)):ℝ :=
  (∫ z in S,indicatorFourier S z)/(ν S).toReal

/-- Exact double-angle control, sharper than the trivial |g|≤measure S. -/
theorem overlap_square_bound (S:Set (Phase m))(hs:MeasurableSet S)
    (hfinite:ν S≠⊤)(hpos:0<(ν S).toReal):
    (overlap S)^2≤(((ν S).toReal)^2+(ν S).toReal/M m)/2 :=by
  let r:ℝ:=(ν S).toReal
  let H:=indicatorFourier S
  have hr0:0<r:=hpos
  have hMeas:=indicatorFourier_meas S hs hfinite
  have hSq:=indicatorFourier_memSq S hs hfinite
  have hL2:MemLp H 2 ν:=
    (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mpr (by
      simpa [H,Real.norm_eq_abs,sq_abs] using hSq.1)
  let Htwo(z:Phase m):ℝ:=H ((2:ℝ) • z)
  have hTwoSq:Integrable (fun z=>(Htwo z)^2) ν:=by
    exact hSq.1.comp_smul (by norm_num : (2:ℝ)≠0)
  have hUV: (∫ z,(Htwo z)^2)≤r/(M m^2):=by
    change (∫ z,(fun z=>H z^2) ((2:ℝ) • z))≤_
    rw [integral_dilate_two (fun z=>H z^2)]
    have h:=mul_le_mul_of_nonneg_left hSq.2 (show 0≤(M m^2)⁻¹ by positivity)
    simpa [div_eq_mul_inv,mul_comm] using h
  have hHL:MemLp Htwo 2 ν:=(memLp_two_iff_integrable_sq_norm
    (hMeas.comp ((continuous_id.const_smul (2:ℝ)).measurable)).aestronglyMeasurable).mpr
      (by simpa [Real.norm_eq_abs,sq_abs] using hTwoSq)
  have point (z:Phase m):2*(H z)^2/r-r≤Htwo z:=by
    let C (w:Phase m):ℝ:=Real.cos (kernelAngle z w)
    letI : IsFiniteMeasure (Measure.restrict ν S) :=
      ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using lt_top_iff_ne_top.mpr hfinite⟩
    have hc : MemLp C 2 (Measure.restrict ν S):=by
      apply MemLp.of_bound
      · unfold C kernelAngle; exact (show Continuous (fun w:Phase m=>Real.cos
          (2*Real.pi*(inner ℝ z.fst w.snd-inner ℝ z.snd w.fst))) by fun_prop).aestronglyMeasurable
      · exact Eventually.of_forall fun _=>by simpa [C,Real.norm_eq_abs] using Real.abs_cos_le_one _
    have hC:=set_integral_sq_le S hs hc hfinite
    rw [←indicatorFourier_cos S hs hfinite z] at hC
    have he(w:Phase m): kernelAngle ((2:ℝ) • z) w=2*kernelAngle z w:=by
      simp [kernelAngle,WithLp.smul_fst,WithLp.smul_snd,inner_smul_left,RCLike.conj_to_real]
      ring
    have h2 : Htwo z=2*(∫ w in S,(C w)^2)-r:=by
      unfold Htwo H
      rw [indicatorFourier_cos S hs hfinite]
      simp_rw [he,Real.cos_two_mul]
      have hC2:= (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp hc
      have hi:Integrable (fun w=>(C w)^2) (Measure.restrict ν S):=by
        simpa [Real.norm_eq_abs,sq_abs] using hC2
      rw [integral_sub (hi.const_mul 2) (integrable_const _),integral_const_mul,integral_const,
        smul_eq_mul,mul_one]
      simp [r,measureReal_def,Measure.restrict_apply MeasurableSet.univ]
    rw [h2]
    have h:(H z)^2/r≤∫ w in S,(C w)^2:=
      (div_le_iff₀ hr0).mpr (by simpa [H,r,mul_comm] using hC)
    rw [mul_div_assoc]
    linarith only [h]
  letI : IsFiniteMeasure (Measure.restrict ν S) :=
    ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using lt_top_iff_ne_top.mpr hfinite⟩
  have hCr:=set_integral_sq_le S hs (hL2.mono_measure Measure.restrict_le_self) hfinite
  have hCtwo:=set_integral_sq_le S hs (hHL.mono_measure Measure.restrict_le_self) hfinite
  have hTwoRes: (∫ z in S,Htwo z^2)≤r/(M m^2):=
    (setIntegral_le_integral hTwoSq (Eventually.of_forall fun _=>sq_nonneg _)).trans hUV
  have habs : |∫ z in S,Htwo z|≤r/M m:=by
    have hh:=mul_le_mul_of_nonneg_left hTwoRes hr0.le
    have hsq := hCtwo.trans hh
    apply (sq_le_sq₀ (abs_nonneg _) (div_nonneg hr0.le (M_pos m).le)).mp
    rw [sq_abs]
    calc
      _ ≤ r*(r/M m^2) := hsq
      _ = _ := by ring
  have hleft : Integrable (fun z=>2*(H z)^2/r-r) (Measure.restrict ν S):=
    ((hSq.1.integrableOn.const_mul 2).div_const r).sub (integrable_const _)
  have hIn : Integrable Htwo (Measure.restrict ν S):=
    (hHL.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have h := integral_mono hleft hIn point
  have hi : Integrable (fun z=>2*(H z)^2/r) (Measure.restrict ν S):=
    ((hSq.1.integrableOn.const_mul 2).div_const r)
  change (∫ z in S,2*(H z)^2/r-r)≤∫ z in S,Htwo z at h
  rw [integral_sub hi (integrable_const _),integral_div,integral_const_mul,integral_const] at h
  simp only [smul_eq_mul,measureReal_def,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter] at h
  have hh := (le_abs_self (∫ z in S,Htwo z)).trans habs
  unfold overlap
  change ((∫ z in S,H z)/r)^2≤(r^2+r/M m)/2
  have Hc : (∫ z in S,H z)^2≤r*(∫ z in S,(H z)^2):=hCr
  have h2 : (2:ℝ)*(∫ z in S,(H z)^2)/r≤r^2+r/M m:=by
    change (2:ℝ)*(∫ z in S,H z^2)/r-r*r≤∫ z in S,Htwo z at h
    nlinarith
  have h3 : ((∫ z in S,H z)/r)^2≤(∫ z in S,(H z)^2)/r:=by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hr0)).mpr
    rw [show ((∫ z in S,H z^2)/r)*r^2=r*(∫ z in S,H z^2) by field_simp [hr0.ne']]
    exact Hc
  rw [mul_div_assoc] at h2
  linarith
end
end F16
