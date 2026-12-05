module
public import GHRAEntropyArcsineDensity
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set
open scoped BigOperators Classical ENNReal Topology

/-- The beta-zero mixture is the actual Cauchy probability density. -/
def entropyCauchyDensity (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1/(Real.pi*(1+t^2)))

theorem entropyCauchyDensity_measurable : Measurable entropyCauchyDensity := by
  unfold entropyCauchyDensity
  fun_prop

private theorem entropyArcSize_support_iff {u t : ℝ} (hu0:0<u) (hu1:u<1) :
    |t|<entropyArcSize u ↔ u < 1/Real.sqrt (1+t^2) := by
  have ha := entropyArcSize_pos hu0 hu1
  have hk : 0<1+t^2 := by positivity
  have hs := Real.sqrt_pos.2 hk
  have he : entropyArcSize u^2*u^2=1-u^2 := by
    rw [entropyArcSize_sq hu0 hu1]
    field_simp [hu0.ne'] <;> ring
  constructor
  · intro h
    have hh := pow_lt_pow_left₀ h (abs_nonneg t) (by norm_num : (2:ℕ)≠0)
    rw [sq_abs] at hh
    have hmul := mul_lt_mul_of_pos_right hh (sq_pos_of_pos hu0)
    rw [he] at hmul
    have hsq : (u*Real.sqrt (1+t^2))^2<1^2 := by
      rw [mul_pow,Real.sq_sqrt hk.le]
      nlinarith
    exact (lt_div_iff₀ hs).2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq)
  · intro h
    have hmul := (lt_div_iff₀ hs).1 h
    have hsq := pow_lt_pow_left₀ hmul (by positivity : 0≤u*Real.sqrt (1+t^2))
      (by norm_num : (2:ℕ)≠0)
    rw [mul_pow,Real.sq_sqrt hk.le] at hsq
    have hmul' : t^2*u^2<entropyArcSize u^2*u^2 := by rw [he]; nlinarith
    have hlt := lt_of_mul_lt_mul_right hmul' (sq_nonneg u)
    rw [←sq_abs t] at hlt
    nlinarith [abs_nonneg t,ha]

/-- The inner u-integral of the arcsine density, by a square-root change of variables. -/
theorem entropy_arcDensity_zero_integral (t : ℝ) :
    (∫⁻ u in Ioo (0:ℝ) 1, entropyArcDensity (entropyArcSize u) t) = entropyCauchyDensity t := by
  let k : ℝ := 1+t^2
  have hk : 0<k := by dsimp [k]; positivity
  let q : ℝ := 1/Real.sqrt k
  have hsk : 0<Real.sqrt k := Real.sqrt_pos.2 hk
  have hq : 0<q := one_div_pos.mpr hsk
  have hq1 : q≤1 := by
    dsimp [q]
    exact (div_le_one hsk).2 (by
      have h := Real.sq_sqrt hk.le
      dsimp [k] at h ⊢
      nlinarith [sq_nonneg t,Real.sqrt_nonneg (1+t^2)])
  have hcut : (∫⁻ u in Ioo (0:ℝ) 1, entropyArcDensity (entropyArcSize u) t) =
      ∫⁻ u in Ioo (0:ℝ) q, entropyArcDensity (entropyArcSize u) t := by
    rw [←lintegral_indicator measurableSet_Ioo,←lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro u
    by_cases hu: u∈Ioo (0:ℝ) 1
    · by_cases hq' : u<q
      · have hm : u∈Ioo (0:ℝ) q := ⟨hu.1,hq'⟩
        simp [hu,hm]
      · have hnot : ¬ |t|<entropyArcSize u := by
          intro ht
          exact hq' ((entropyArcSize_support_iff hu.1 hu.2).1 ht)
        have hnm : u∉Ioo (0:ℝ) q := fun h=>hq' h.2
        simp [hu,hnm,entropyArcDensity,hnot]
    · have hnm : u∉Ioo (0:ℝ) q := fun h=>hu ⟨h.1,h.2.trans_le hq1⟩
      simp [hu,hnm]
  rw [hcut]
  let f : ℝ→ℝ := fun u=>Real.sqrt (1-k*u^2)
  let f' : ℝ→ℝ := fun u=> -k*u/Real.sqrt (1-k*u^2)
  have harg (u : ℝ) (hu : u∈Ioo (0:ℝ) q) : 0<1-k*u^2 := by
    have h := (lt_div_iff₀ hsk).mp hu.2
    have hs := pow_lt_pow_left₀ h (mul_nonneg hu.1.le (Real.sqrt_nonneg k)) (by norm_num : (2:ℕ)≠0)
    rw [mul_pow,Real.sq_sqrt hk.le] at hs
    nlinarith
  have hf : ∀ u∈Ioo (0:ℝ) q, HasDerivWithinAt f (f' u) (Ioo 0 q) u := by
    intro u hu
    have hin : HasDerivAt (fun v:ℝ=>1-k*v^2) (-k*(2*u)) u := by
      convert (hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_pow 2 u).const_mul k) using 1 <;> ring
    have hout := (Real.hasDerivAt_sqrt (harg u hu).ne').comp u hin
    convert hout.hasDerivWithinAt (s := Ioo (0:ℝ) q) using 1 <;> first | rfl | (funext v; rfl) | (dsimp [f']; field_simp [(Real.sqrt_pos.2 (harg u hu)).ne'] <;> ring)
  have hinj : InjOn f (Ioo (0:ℝ) q) := by
    intro u hu v hv h
    have he := congrArg (fun z:ℝ=>z^2) h
    dsimp [f] at he
    rw [Real.sq_sqrt (harg u hu).le,Real.sq_sqrt (harg v hv).le] at he
    have hz : k*(u^2-v^2)=0 := by nlinarith
    have hsq : u^2=v^2 := by rcases mul_eq_zero.mp hz with h0|h0; exact (hk.ne' h0).elim; linarith
    nlinarith [hu.1,hv.1]
  have him : f '' Ioo (0:ℝ) q=Ioo (0:ℝ) 1 := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hp := Real.sqrt_pos.2 (harg u hu)
      have hsq := Real.sq_sqrt (harg u hu).le
      have hh : 0<k*u^2 := mul_pos hk (sq_pos_of_pos hu.1)
      exact ⟨hp,by dsimp [f]; nlinarith⟩
    · intro hv
      let u:=Real.sqrt ((1-v^2)/k)
      have harg' : 0<(1-v^2)/k := div_pos (by nlinarith [hv.1,hv.2]) hk
      have hu0 : 0<u := Real.sqrt_pos.2 harg'
      have husq : u^2=(1-v^2)/k := Real.sq_sqrt harg'.le
      have hh : (u*Real.sqrt k)^2<1^2 := by
        rw [mul_pow,husq,Real.sq_sqrt hk.le]
        field_simp [hk.ne'] <;> nlinarith [sq_pos_of_pos hv.1]
      have huq : u<q := (lt_div_iff₀ hsk).2 (lt_of_pow_lt_pow_left₀ 2 zero_le_one hh)
      refine ⟨u,⟨hu0,huq⟩,?_⟩
      dsimp [f]
      rw [husq]
      have he : 1-k*((1-v^2)/k)=v^2 := by field_simp [hk.ne'] <;> ring
      rw [he,Real.sqrt_sq_eq_abs,abs_of_pos hv.1]
  have hJ := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hf hinj
    (fun _=>ENNReal.ofReal (1/(Real.pi*k)))
  rw [him,setLIntegral_const,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,mul_one] at hJ
  have hpoint (u : ℝ) (hu : u∈Ioo (0:ℝ) q) :
      entropyArcDensity (entropyArcSize u) t = ENNReal.ofReal |f' u| *ENNReal.ofReal (1/(Real.pi*k)) := by
    have hu1:=hu.2.trans_le hq1
    have hst := (entropyArcSize_support_iff hu.1 hu1).2 hu.2
    have hsq : entropyArcSize u^2-t^2=(1-k*u^2)/u^2 := by
      rw [entropyArcSize_sq hu.1 hu1]
      dsimp [k]
      field_simp [hu.1.ne'] <;> ring
    have hsqrt : Real.sqrt (entropyArcSize u^2-t^2)=Real.sqrt (1-k*u^2)/u := by
      rw [hsq,Real.sqrt_div (harg u hu).le,Real.sqrt_sq_eq_abs,abs_of_pos hu.1]
    rw [entropyArcDensity,if_pos hst,hsqrt,←ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    dsimp [f']
    rw [neg_mul,neg_div,abs_neg,abs_of_pos (div_pos (mul_pos hk hu.1) (Real.sqrt_pos.2 (harg u hu)))]
    field_simp [Real.pi_ne_zero,hk.ne',hu.1.ne',(Real.sqrt_pos.2 (harg u hu)).ne'] <;> ring
  calc
    _ = ∫⁻ u in Ioo (0:ℝ) q, ENNReal.ofReal |f' u| *ENNReal.ofReal (1/(Real.pi*k)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact hpoint u hu
    _ = entropyCauchyDensity t := by simpa [entropyCauchyDensity,k] using hJ.symm

/-- Every nonnegative expectation of the beta-zero real mixture is the Cauchy expectation. -/
theorem entropyRealMixture_zero_lintegral (H : ℝ→ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ t,H t ∂entropyRealMixture 0) = ∫⁻ t,entropyCauchyDensity t*H t := by
  have hM : Measurable (fun p : ℝ×ℝ=>H (entropyArcSize p.1*Real.cos p.2)) := hH.comp entropyMixMap_measurable
  rw [entropyRealMixture,lintegral_map hH entropyMixMap_measurable,entropyParamMeasure,lintegral_prod _ hM.aemeasurable]
  have hinner : ∀ᵐ u ∂(volume.restrict (Ioo (0:ℝ) 1)),
      (∫⁻ θ,H (entropyArcSize u*Real.cos θ) ∂angleMeasure)=
       ∫⁻ t,entropyArcDensity (entropyArcSize u) t*H t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have h := entropy_arcsine_lintegral (entropyArcSize u) (entropyArcSize_pos hu.1 hu.2) H hH
    rw [arcsineMeasure,lintegral_map hH (by fun_prop)] at h
    exact h
  rw [lintegral_congr_ae hinner]
  have hm : Measurable (fun p : ℝ×ℝ=>entropyArcDensity (entropyArcSize p.1) p.2*H p.2) :=
    (entropyArcDensity_measurable.comp ((entropyArcSize_measurable.comp measurable_fst).prodMk measurable_snd)).mul
      (hH.comp measurable_snd)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro t
  have hMt : Measurable (fun u : ℝ=>entropyArcDensity (entropyArcSize u) t) :=
    entropyArcDensity_measurable.comp (entropyArcSize_measurable.prodMk measurable_const)
  rw [lintegral_mul_const _ hMt]
  rw [entropy_arcDensity_zero_integral]

/-- Actual equality of the beta-zero real mixture with Cauchy density. -/
theorem entropyRealMixture_zero_density :
    entropyRealMixture 0=volume.withDensity entropyCauchyDensity := by
  ext s hs
  have h := entropyRealMixture_zero_lintegral (s.indicator (fun _=>1))
    (measurable_const.indicator hs)
  rw [lintegral_indicator_fun_one hs] at h
  rw [h,withDensity_apply _ hs,←lintegral_indicator hs]
  apply lintegral_congr
  intro t
  by_cases ht:t∈s <;> simp [ht]

end GHRAOne
