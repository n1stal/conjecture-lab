module
public import F16Proof.MassTV
@[expose] public section
/-! Literal probability/TV geometry, applicable to countable mixed physical
spectra and their actual mean law. -/
namespace F16
noncomputable section
open MeasureTheory Filter Set Complex
open scoped ENNReal BigOperators RealInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {m:ℕ}
local notation "ν" => (volume : Measure (Phase m))

structure ProbabilityDensity (m:ℕ) where
  fn:Phase m→ℝ
  nonneg:∀ z,0≤fn z
  measurable:Measurable fn
  integrable:Integrable fn volume
  mass:∫ z,fn z=1

theorem ProbabilityDensity.lmass (p:ProbabilityDensity m):
    ∫⁻ z,ENNReal.ofReal (p.fn z)=1 := by
  rw [←ofReal_integral_eq_lintegral_ofReal p.integrable
    (Eventually.of_forall p.nonneg),p.mass,ENNReal.ofReal_one]

def probP (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):ProbabilityDensity m where
  fn:=densityP ρ
  nonneg z:=div_nonneg (B_nonneg ρ hρ z) (M_pos m).le
  measurable:=(B_measurable ρ).div_const _
  integrable:= (B_integrable ρ hρ).div_const _
  mass:=densityP_mass ρ hρ

theorem probP_memLp (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    MemLp (probP ρ hρ).fn 2 ν := by
  exact (B_memLp ρ).const_mul (M m)⁻¹ |>.congr_norm
    (by exact (probP ρ hρ).measurable.aestronglyMeasurable)
    (Eventually.of_forall fun z=>by
      change ‖(M m)⁻¹*B ρ z‖=‖B ρ z/M m‖
      rw [div_eq_mul_inv,mul_comm])

theorem convolution_nonneg_mass {a b:Phase m→ℝ}
    (ha:Measurable a)(hb:Measurable b)
    (hap:∀z,0≤a z)(hbp:∀z,0≤b z)
    (ha1:Integrable a ν)(hb1:Integrable b ν)(ha2:MemLp a 2 ν)(hb2:MemLp b 2 ν) :
    Integrable (convolution a b) ν ∧
      (∫ s,convolution a b s)=(∫ z,a z)*(∫ z,b z) := by
  have h := convolution_lmass ha hb hap hbp ha2 hb2
  rw [←ofReal_integral_eq_lintegral_ofReal ha1 (Eventually.of_forall hap),
    ←ofReal_integral_eq_lintegral_ofReal hb1 (Eventually.of_forall hbp),
    ←ENNReal.ofReal_mul (integral_nonneg hap)] at h
  have hi:= (lintegral_ofReal_ne_top_iff_integrable
    (convolution_measurable ha hb).aestronglyMeasurable
    (Eventually.of_forall (convolution_nonneg hap hbp))).mp (by rw [h];exact ENNReal.ofReal_ne_top)
  refine ⟨hi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (convolution_nonneg hap hbp))] at h
  exact ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (convolution_nonneg hap hbp))
    (mul_nonneg (integral_nonneg hap) (integral_nonneg hbp)) |>.mp h

theorem average_lmass (p:ProbabilityDensity m)(hp:MemLp p.fn 2 ν):
    ∫⁻ h,ENNReal.ofReal (averageDensity p.fn h)=1 :=by
  unfold averageDensity
  simp_rw [ENNReal.ofReal_mul (sq_nonneg (M m))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal (M m^2)*(∫⁻ h,(fun s=>ENNReal.ofReal (convolution p.fn p.fn s)) ((2:ℝ) • h))=1
  have he := lintegral_dilate_two (fun s=>ENNReal.ofReal (convolution p.fn p.fn s))
  rw [he,convolution_lmass p.measurable p.measurable p.nonneg p.nonneg hp hp,p.lmass]
  simp only [one_mul,mul_one]
  rw [←ENNReal.ofReal_mul (sq_nonneg (M m)),
    mul_inv_cancel₀ (pow_ne_zero _ (M_ne_zero m)),ENNReal.ofReal_one]

def averageProb (p:ProbabilityDensity m)(hp:MemLp p.fn 2 ν):ProbabilityDensity m where
  fn:=averageDensity p.fn
  nonneg h:=mul_nonneg (sq_nonneg _) (convolution_nonneg p.nonneg p.nonneg _)
  measurable:=measurable_const.mul
    ((convolution_measurable p.measurable p.measurable).comp ((continuous_id.const_smul (2:ℝ)).measurable))
  integrable:=by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (show AEStronglyMeasurable (averageDensity p.fn) ν from
        (measurable_const.mul ((convolution_measurable p.measurable p.measurable).comp
          ((continuous_id.const_smul (2:ℝ)).measurable))).aestronglyMeasurable)
      (Eventually.of_forall fun h=>mul_nonneg (sq_nonneg _) (convolution_nonneg p.nonneg p.nonneg _))).mp
    rw [average_lmass p hp];norm_num
  mass:=by
    have h := convolution_nonneg_mass p.measurable p.measurable p.nonneg p.nonneg
      p.integrable p.integrable hp hp
    unfold averageDensity
    rw [integral_const_mul,integral_dilate_two, h.2,p.mass,one_mul,mul_one,
      mul_inv_cancel₀ (pow_ne_zero _ (M_ne_zero m))]

theorem TV_integrable (p q:ProbabilityDensity m):
    Integrable (fun z=>|p.fn z-q.fn z|) ν :=
  (p.integrable.sub q.integrable).abs

theorem TV_nonneg (p q:ProbabilityDensity m):0≤TV p.fn q.fn :=
  mul_nonneg (by norm_num) (integral_nonneg fun _=>abs_nonneg _)

theorem TV_symm (a b:Phase m→ℝ):TV a b=TV b a :=by
  unfold TV
  simp_rw [abs_sub_comm]

theorem TV_triangle (p q r:ProbabilityDensity m):
    TV p.fn r.fn≤TV p.fn q.fn+TV q.fn r.fn :=by
  unfold TV
  rw [←mul_add,←integral_add (TV_integrable p q) (TV_integrable q r)]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (TV_integrable p r) ((TV_integrable p q).add (TV_integrable q r)) (by
      intro z
      simpa [sub_add_sub_cancel] using abs_add_le (p.fn z-q.fn z) (q.fn z-r.fn z)))
    (by norm_num)

theorem TV_dominated (p q:ProbabilityDensity m)(w:ℝ)(hw0:0≤w)(hw1:w≤1)
    (h:∀z,w*q.fn z≤p.fn z):
    TV p.fn q.fn≤1-w :=by
  have hh(z:Phase m):|p.fn z-q.fn z|≤
      (p.fn z-w*q.fn z)+(1-w)*q.fn z := by
    have h0:=h z
    have h1:=mul_nonneg (sub_nonneg.mpr hw1) (q.nonneg z)
    rw [abs_le]
    constructor <;> linarith
  have hk:=integral_mono (TV_integrable p q)
    ((p.integrable.sub (q.integrable.const_mul w)).add (q.integrable.const_mul (1-w))) hh
  have hi1:Integrable (fun z=>p.fn z-w*q.fn z) ν:=p.integrable.sub (q.integrable.const_mul w)
  have hi2:Integrable (fun z=>(1-w)*q.fn z) ν:=q.integrable.const_mul _
  have hi3:Integrable (fun z=>w*q.fn z) ν:=q.integrable.const_mul _
  change (∫ z,|p.fn z-q.fn z|)≤∫ z,(p.fn z-w*q.fn z)+(1-w)*q.fn z at hk
  rw [integral_add hi1 hi2,integral_sub p.integrable hi3,
    integral_const_mul,integral_const_mul,p.mass,q.mass] at hk
  unfold TV
  linarith

def pureSquareProb (ρ:DensitySpectrum m)(i:ℕ):ProbabilityDensity m where
  fn:=fun z=>(pureAmp (ρ.wave i) z)^2
  nonneg _:=sq_nonneg _
  measurable:=(pureAmp_measurable (ρ.wave_meas i)).pow_const 2
  integrable:=by
    simpa [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm (pureAmp_memLp ρ i).aestronglyMeasurable).mp
        (pureAmp_memLp ρ i)
  mass:=by
    simpa [pow_two] using spectral_amp_orthogonal ρ i i

theorem mean_pure_TV (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)
    (i:ℕ)(hi:purity ρ≤ρ.weight i):
    TV (averageProb (probP ρ hρ) (probP_memLp ρ hρ)).fn
      (pureSquareProb ρ i).fn≤2*(1-purity ρ) :=by
  have hwt:=weight_le_one ρ i
  have hw:(ρ.weight i)^2≤1:=by nlinarith [ρ.weight_nonneg i]
  have hd (z:Phase m):ρ.weight i^2*(pureSquareProb ρ i).fn z≤
      (averageProb (probP ρ hρ) (probP_memLp ρ hρ)).fn z :=by
    change _≤averageDensity (densityP ρ) z
    rw [densityP_mean_identity]
    have hh:pairWeight ρ (i,i)*pairDensity ρ (i,i) z≤
        ∑' ij,pairWeight ρ ij*pairDensity ρ ij z :=
      (pairTerm_summable ρ z).le_tsum (i,i)
        (fun ij _=>mul_nonneg (pairWeight_nonneg ρ ij) (sq_nonneg _))
    have hre:amp (ρ.wave i) (ρ.wave i) z=(pureAmp (ρ.wave i) z:ℂ):=by
      apply Complex.ext
      · rfl
      · simp [amp_self_real]
    simpa [pairWeight,pairDensity,pureSquareProb,hre,Real.norm_eq_abs,sq_abs,pow_two] using hh
  have h:=TV_dominated (averageProb (probP ρ hρ) (probP_memLp ρ hρ))
    (pureSquareProb ρ i) ((ρ.weight i)^2) (sq_nonneg _) hw hd
  have h1:1-(ρ.weight i)^2≤2*(1-purity ρ):=by
    nlinarith [sq_nonneg (1-ρ.weight i)]
  exact h.trans h1

/-- Convolution difference is bounded by two nonnegative convolutions.
Every slice is integrable by L², and the full norms by the proved L¹ mass. -/
theorem mean_difference_pointwise (p q:ProbabilityDensity m)
    (hp:MemLp p.fn 2 ν)(hq:MemLp q.fn 2 ν)(s:Phase m):
    |convolution p.fn p.fn s-convolution q.fn q.fn s|≤
      convolution (fun z=>|p.fn z-q.fn z|) p.fn s+
        convolution q.fn (fun z=>|p.fn z-q.fn z|) s :=by
  let F(z:Phase m):ℝ:=p.fn z*p.fn (s-z)-q.fn z*q.fn (s-z)
  have h1 : Integrable (fun z=>p.fn z*p.fn (s-z)) ν :=
    hp.integrable_mul (hp.comp_measurePreserving (phase_reflect_preserving s))
  have h2 : Integrable (fun z=>q.fn z*q.fn (s-z)) ν :=
    hq.integrable_mul (hq.comp_measurePreserving (phase_reflect_preserving s))
  have ha : MemLp (fun z=>|p.fn z-q.fn z|) 2 ν := by
    simpa [Real.norm_eq_abs] using (hp.sub hq).norm
  have h3 : Integrable (fun z=>|p.fn z-q.fn z| *p.fn (s-z)) ν :=
    ha.integrable_mul (hp.comp_measurePreserving (phase_reflect_preserving s))
  have h4 : Integrable (fun z=>q.fn z* |p.fn (s-z)-q.fn (s-z)|) ν :=
    hq.integrable_mul (ha.comp_measurePreserving (phase_reflect_preserving s))
  unfold convolution
  rw [←integral_sub h1 h2,←integral_add h3 h4]
  calc
    _ ≤ ∫ z,|F z| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
    _ ≤ _ := integral_mono (h1.sub h2).abs (h3.add h4) (by
      intro z
      have he:F z=(p.fn z-q.fn z)*p.fn (s-z)+q.fn z*(p.fn (s-z)-q.fn (s-z)):=by dsimp[F];ring
      change |F z|≤|p.fn z-q.fn z| *p.fn (s-z)+q.fn z* |p.fn (s-z)-q.fn (s-z)|
      rw [he]
      have h:=abs_add_le ((p.fn z-q.fn z)*p.fn (s-z)) (q.fn z*(p.fn (s-z)-q.fn (s-z)))
      simpa [abs_mul,abs_of_nonneg (p.nonneg _),abs_of_nonneg (q.nonneg _)] using h)

theorem mean_TV_contraction (p q:ProbabilityDensity m)
    (hp:MemLp p.fn 2 ν)(hq:MemLp q.fn 2 ν):
    TV (averageProb p hp).fn (averageProb q hq).fn≤2*TV p.fn q.fn :=by
  let d(z:Phase m):ℝ:=|p.fn z-q.fn z|
  have hm:Measurable d:=by
    simpa [d,Real.norm_eq_abs] using (p.measurable.sub q.measurable).norm
  have hi:Integrable d ν:=TV_integrable p q
  have h2 : MemLp d 2 ν:=by simpa [d,Real.norm_eq_abs] using (hp.sub hq).norm
  have hc1:=convolution_nonneg_mass hm p.measurable (fun _=>abs_nonneg _) p.nonneg hi p.integrable h2 hp
  have hc2:=convolution_nonneg_mass q.measurable hm q.nonneg (fun _=>abs_nonneg _) q.integrable hi hq h2
  let D(s:Phase m):ℝ:=|convolution p.fn p.fn s-convolution q.fn q.fn s|
  have hpp:=convolution_nonneg_mass p.measurable p.measurable p.nonneg p.nonneg p.integrable p.integrable hp hp
  have hqq:=convolution_nonneg_mass q.measurable q.measurable q.nonneg q.nonneg q.integrable q.integrable hq hq
  have hD:Integrable D ν:=(hpp.1.sub hqq.1).abs
  have hh:=integral_mono hD (hc1.1.add hc2.1) (mean_difference_pointwise p q hp hq)
  change (∫ s,D s)≤∫ s,convolution d p.fn s+convolution q.fn d s at hh
  rw [integral_add hc1.1 hc2.1,hc1.2,hc2.2,p.mass,q.mass,mul_one,one_mul] at hh
  unfold TV
  change (1/2)*(∫ h,|M m^2*convolution p.fn p.fn ((2:ℝ) • h)-
      M m^2*convolution q.fn q.fn ((2:ℝ) • h)|)≤2*((1/2)*(∫ z,d z))
  simp_rw [←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (M m))]
  rw [integral_const_mul]
  change (1/2)*(M m^2*(∫ h,D ((2:ℝ) • h)))≤_
  rw [integral_dilate_two]
  have he:(1/2:ℝ)*(M m^2*((M m^2)⁻¹*(∫ x,D x)))=(1/2)*(∫ x,D x):=by
    field_simp [M_ne_zero m]
  rw [he]
  linarith

end
end F16
