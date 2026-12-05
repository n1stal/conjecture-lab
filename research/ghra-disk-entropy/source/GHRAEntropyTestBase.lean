module
public import GHRAEntropyBase
public import GHRAEntropyArcsine
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Complex
open scoped BigOperators Classical ENNReal Topology
variable {K : Set ℂ}

/-- Real-line stereographic coordinate on the unit circle, omitting 1. -/
def entropyStereo (t : ℝ) : ℂ := ((t : ℂ)+Complex.I)/((t : ℂ)-Complex.I)

theorem entropyStereo_denom_ne (t : ℝ) : (t:ℂ)-Complex.I ≠ 0 := by
  intro h
  have he:=congrArg Complex.im h
  simp at he

theorem entropyStereo_denom_norm (t : ℝ) : ‖(t:ℂ)-Complex.I‖ = Real.sqrt (1+t^2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.I_re,sub_zero,Complex.sub_im,
    Complex.ofReal_im,Complex.I_im,zero_sub]
  congr 1
  ring

theorem entropyStereo_num_norm (t : ℝ) : ‖(t:ℂ)+Complex.I‖ = Real.sqrt (1+t^2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero,Complex.add_im,
    Complex.ofReal_im,Complex.I_im,zero_add]
  congr 1
  ring

theorem entropyStereo_norm (t : ℝ) : ‖entropyStereo t‖=1 := by
  rw [entropyStereo,norm_div,entropyStereo_num_norm,entropyStereo_denom_norm]
  exact div_self (Real.sqrt_pos.2 (by positivity)).ne'

theorem entropyStereo_ne_one (t : ℝ) : entropyStereo t ≠ 1 := by
  intro h
  have he := (div_eq_iff (entropyStereo_denom_ne t)).mp h
  have hh := congrArg Complex.im he
  norm_num at hh

theorem entropyStereo_continuous : Continuous entropyStereo := by
  unfold entropyStereo
  exact (Complex.continuous_ofReal.add continuous_const).div
    (Complex.continuous_ofReal.sub continuous_const) entropyStereo_denom_ne

theorem entropyStereo_chord_one (t : ℝ) :
    dist (entropyStereo t) 1 = 2/Real.sqrt (1+t^2) := by
  have h : entropyStereo t - 1 = (2*Complex.I)/((t:ℂ)-Complex.I) := by
    unfold entropyStereo
    field_simp [entropyStereo_denom_ne t] <;> ring
  rw [dist_eq_norm,h,norm_div,norm_mul,Complex.norm_I,mul_one,entropyStereo_denom_norm]
  norm_num

theorem entropyStereo_chord (x t : ℝ) :
    dist (entropyStereo x) (entropyStereo t) =
      2*|x-t|/(Real.sqrt (1+x^2)*Real.sqrt (1+t^2)) := by
  have h : entropyStereo x - entropyStereo t =
      (-2*Complex.I*((x:ℂ)-(t:ℂ)))/(((x:ℂ)-Complex.I)*((t:ℂ)-Complex.I)) := by
    unfold entropyStereo
    field_simp [entropyStereo_denom_ne x,entropyStereo_denom_ne t] <;> ring
  rw [dist_eq_norm,h,norm_div,norm_mul,norm_mul,Complex.norm_I,mul_one,
    norm_mul,entropyStereo_denom_norm,entropyStereo_denom_norm,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  norm_num

theorem entropyStereo_injective : Function.Injective entropyStereo := by
  intro x t h
  have hd := entropyStereo_chord x t
  rw [h,dist_self] at hd
  have hp : 0 < Real.sqrt (1+x^2)*Real.sqrt (1+t^2) := by positivity
  have hz : 2*|x-t|=0 := (div_eq_zero_iff.mp hd.symm).resolve_right hp.ne'
  have hz' : |x-t|=0 := by linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp hz')

theorem entropyStereo_surj {z : ℂ} (hz : ‖z‖=1) (hne : z≠1) :
    ∃ t : ℝ, entropyStereo t=z := by
  have hsq : z.re^2+z.im^2=1 := by
    have h:=Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at h
    nlinarith
  have hre : z.re<1 := by
    have hle : z.re≤1 := by simpa [hz] using Complex.re_le_norm z
    rcases lt_or_eq_of_le hle with hl | he
    · exact hl
    · exfalso
      apply hne
      have hi : z.im=0 := by nlinarith [sq_nonneg z.im]
      exact Complex.ext (by simpa using he) (by simpa using hi)
  let t : ℝ := z.im/(1-z.re)
  have hd : 1-z.re≠0 := by linarith
  have h1 : t*(1-z.re)=z.im := by dsimp [t]; exact div_mul_cancel₀ _ hd
  have h2 : t*z.im=1+z.re := by
    dsimp [t]
    field_simp [hd]
    nlinarith [hsq]
  have he : ((t:ℂ)-Complex.I)*z=(t:ℂ)+Complex.I := by
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.I_re,sub_zero,
        Complex.sub_im,Complex.ofReal_im,Complex.I_im,zero_sub,Complex.add_re,add_zero]
      nlinarith [h1]
    · simp only [Complex.mul_im,Complex.sub_re,Complex.ofReal_re,Complex.I_re,sub_zero,
        Complex.sub_im,Complex.ofReal_im,Complex.I_im,zero_sub,Complex.add_im,zero_add]
      nlinarith [h2]
  refine ⟨t,?_⟩
  unfold entropyStereo
  exact (div_eq_iff (entropyStereo_denom_ne t)).2 (by simpa [mul_comm] using he.symm)

/-- Arc parameter a_u; totalized only outside the actual interval 0<u<1. -/
def entropyArcSize (u : ℝ) : ℝ := Real.sqrt (1-u^2)/u

theorem entropyArcSize_measurable : Measurable entropyArcSize := by
  unfold entropyArcSize
  fun_prop

theorem entropyArcSize_pos {u : ℝ} (hu0 : 0<u) (hu1 : u<1) : 0<entropyArcSize u := by
  unfold entropyArcSize
  exact div_pos (Real.sqrt_pos.2 (by nlinarith)) hu0

theorem entropyArcSize_sq {u : ℝ} (hu0 : 0<u) (hu1 : u<1) :
    entropyArcSize u ^ 2 = u⁻¹ ^ 2 - 1 := by
  unfold entropyArcSize
  rw [div_pow,Real.sq_sqrt (by nlinarith : 0≤1-u^2)]
  field_simp [hu0.ne'] <;> ring

theorem entropyArcSize_sqrt_one_add {u : ℝ} (hu0 : 0<u) (hu1 : u<1) :
    Real.sqrt (1+entropyArcSize u^2) = u⁻¹ := by
  rw [entropyArcSize_sq hu0 hu1]
  have h : 1+(u⁻¹^2-1)=u⁻¹^2 := by ring
  rw [h,Real.sqrt_sq_eq_abs,abs_of_pos (inv_pos.mpr hu0)]

theorem entropyArcSize_antitone {u v : ℝ} (hu0 : 0<u) (huv : u≤v) (hv1 : v<1) :
    entropyArcSize v≤entropyArcSize u := by
  have hv0 := hu0.trans_le huv
  have hu1 := huv.trans_lt hv1
  have hle : v⁻¹≤u⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hu0 huv
  have hs := pow_le_pow_left₀ (inv_nonneg.mpr hv0.le) hle 2
  have hsq : entropyArcSize v^2≤entropyArcSize u^2 := by
    rw [entropyArcSize_sq hv0 hv1,entropyArcSize_sq hu0 hu1]
    linarith
  nlinarith [entropyArcSize_pos hu0 hu1,entropyArcSize_pos hv0 hv1]

def entropyParamMeasure (β : ℝ) : Measure (ℝ×ℝ) :=
  (volume.restrict (Ioo β 1)).prod angleMeasure

def entropyRealMixture (β : ℝ) : Measure ℝ :=
  Measure.map (fun p : ℝ×ℝ => entropyArcSize p.1 * Real.cos p.2) (entropyParamMeasure β)

theorem entropyMixMap_measurable : Measurable (fun p : ℝ×ℝ => entropyArcSize p.1 * Real.cos p.2) :=
  (entropyArcSize_measurable.comp measurable_fst).mul (Real.continuous_cos.measurable.comp measurable_snd)

theorem entropyParamMeasure_mass {β : ℝ} (hβ1 : β≤1) :
    entropyParamMeasure β Set.univ=ENNReal.ofReal (1-β) := by
  unfold entropyParamMeasure
  rw [←Set.univ_prod_univ,Measure.prod_prod,measure_univ (μ:=angleMeasure),mul_one,
    Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioo]

theorem entropyRealMixture_mass {β : ℝ} (hβ1 : β≤1) :
    entropyRealMixture β Set.univ=ENNReal.ofReal (1-β) := by
  unfold entropyRealMixture
  rw [Measure.map_apply entropyMixMap_measurable MeasurableSet.univ,Set.preimage_univ]
  exact entropyParamMeasure_mass hβ1

/-- Put the real stereo law directly on any compact containing the radius-r circle. -/
def entropyStereoInto {r : ℝ} (hc : entropyCircle r⊆K)
    (y : K) (hy : ‖(y:ℂ)‖=r) (t : ℝ) : K :=
  ⟨(y:ℂ)*entropyStereo t,hc (by
    change dist ((y:ℂ)*entropyStereo t) 0 = r
    rw [dist_zero_right,norm_mul,hy,entropyStereo_norm,mul_one])⟩

theorem entropyStereoInto_measurable {r : ℝ} (hc : entropyCircle r⊆K)
    (y : K) (hy : ‖(y:ℂ)‖=r) : Measurable (entropyStereoInto hc y hy) :=
  (continuous_const.mul entropyStereo_continuous).measurable.subtype_mk

theorem entropyStereoInto_ne {r : ℝ} (hr : 0<r) (hc : entropyCircle r⊆K)
    (y : K) (hy : ‖(y:ℂ)‖=r) (t : ℝ) : entropyStereoInto hc y hy t≠y := by
  intro h
  have hy0 : (y:ℂ)≠0 := by
    intro hz
    rw [hz,norm_zero] at hy
    linarith
  have he : (y:ℂ)*entropyStereo t=(y:ℂ)*1 := by
    simpa [entropyStereoInto] using congrArg Subtype.val h
  exact entropyStereo_ne_one t (mul_left_cancel₀ hy0 he)

theorem entropyStereoInto_injective {r : ℝ} (hr : 0<r) (hc : entropyCircle r⊆K)
    (y : K) (hy : ‖(y:ℂ)‖=r) : Function.Injective (entropyStereoInto hc y hy) := by
  intro s t h
  have hy0 : (y:ℂ)≠0 := by
    intro hz
    rw [hz,norm_zero] at hy
    linarith
  exact entropyStereo_injective (mul_left_cancel₀ hy0 (congrArg Subtype.val h))

theorem entropyStereoInto_surj {r : ℝ} (hr : 0<r) (hc : entropyCircle r⊆K)
    (y : K) (hy : ‖(y:ℂ)‖=r) (x : K) (hx : ‖(x:ℂ)‖=r) (hxy : x≠y) :
    ∃ t : ℝ, entropyStereoInto hc y hy t=x := by
  have hy0 : (y:ℂ)≠0 := by
    intro hz
    rw [hz,norm_zero] at hy
    linarith
  have hz : ‖(x:ℂ)/(y:ℂ)‖=1 := by rw [norm_div,hx,hy,div_self hr.ne']
  have hne : (x:ℂ)/(y:ℂ)≠1 := by
    intro h
    apply hxy
    apply Subtype.ext
    simpa using (div_eq_iff hy0).mp h
  obtain ⟨t,ht⟩ := entropyStereo_surj hz hne
  refine ⟨t,Subtype.ext ?_⟩
  change (y:ℂ)*entropyStereo t=(x:ℂ)
  rw [ht]
  field_simp [hy0] <;> ring

theorem entropyStereoInto_chord_y {r : ℝ} (hc : entropyCircle r⊆K)
    (y : K) (hy : ‖(y:ℂ)‖=r) (t : ℝ) :
    dist (entropyStereoInto hc y hy t) y=r*(2/Real.sqrt (1+t^2)) := by
  change dist ((y:ℂ)*entropyStereo t) (y:ℂ) = _
  rw [dist_eq_norm]
  have h : (y:ℂ)*entropyStereo t-(y:ℂ)=(y:ℂ)*(entropyStereo t-1) := by ring
  rw [h,norm_mul,hy,←dist_eq_norm,entropyStereo_chord_one]

theorem entropyStereoInto_chord {r : ℝ} (hc : entropyCircle r⊆K)
    (y : K) (hy : ‖(y:ℂ)‖=r) (s t : ℝ) :
    dist (entropyStereoInto hc y hy s) (entropyStereoInto hc y hy t)=
      r*(2*|s-t|/(Real.sqrt (1+s^2)*Real.sqrt (1+t^2))) := by
  change dist ((y:ℂ)*entropyStereo s) ((y:ℂ)*entropyStereo t) = _
  rw [dist_eq_norm]
  rw [←mul_sub,norm_mul,hy,←dist_eq_norm,entropyStereo_chord]

def entropySigma {r : ℝ} (hc : entropyCircle r⊆K)
    (y : K) (hy : ‖(y:ℂ)‖=r) (β : ℝ) : Measure K :=
  Measure.map (entropyStereoInto hc y hy) (entropyRealMixture β)

theorem entropySigma_mass {r β : ℝ} (hc : entropyCircle r⊆K)
    (y : K) (hy : ‖(y:ℂ)‖=r) (hβ1 : β≤1) :
    entropySigma hc y hy β Set.univ=ENNReal.ofReal (1-β) := by
  unfold entropySigma
  rw [Measure.map_apply (entropyStereoInto_measurable hc y hy) MeasurableSet.univ,Set.preimage_univ]
  exact entropyRealMixture_mass hβ1

def entropyTestMeasure {r : ℝ} (hc : entropyCircle r⊆K)
    (y : K) (hy : ‖(y:ℂ)‖=r) (β : ℝ) : Measure K :=
  entropySigma hc y hy β + ENNReal.ofReal β • Measure.dirac y

theorem entropyTestMeasure_probability {r β : ℝ} (hc : entropyCircle r⊆K)
    (y : K) (hy : ‖(y:ℂ)‖=r) (hβ0 : 0≤β) (hβ1 : β≤1) :
    IsProbabilityMeasure (entropyTestMeasure hc y hy β) := by
  constructor
  unfold entropyTestMeasure
  rw [Measure.add_apply,Measure.smul_apply,entropySigma_mass hc y hy hβ1]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ y),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hβ1) hβ0]
  have h : 1-β+β=1 := by ring
  rw [h,ENNReal.ofReal_one]

end GHRAOne
