module
public import F16Proof.FourierPenalty
@[expose] public section
/-! Final physical averaging contradiction. Every quantitative hypothesis
is discharged by the literal countable density spectrum, not a proxy. -/
namespace F16
noncomputable section
open MeasureTheory Filter Set Complex
open scoped ENNReal BigOperators RealInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {m:ℕ}
local notation "ν" => (volume : Measure (Phase m))

def badSet (ρ:DensitySpectrum m)(r0:ℝ):Set (Phase m):=
  {h|r0<shiftSize ρ h}
def badMass (ρ:DensitySpectrum m)(r0:ℝ):ℝ:=
  ∫ h in badSet ρ r0,averageDensity (flatU ρ) h
def flatKappa (ρ:DensitySpectrum m):ℝ:=flatL ρ/M m^2

theorem badSet_measurable (ρ:DensitySpectrum m)(r0:ℝ):
    MeasurableSet (badSet ρ r0):=measurableSet_lt measurable_const (shiftSize_measurable ρ)

theorem flatKappa_eq (ρ:DensitySpectrum m):flatKappa ρ=flatZ ρ/purity ρ:=by
  unfold flatKappa flatZ coeffK
  field_simp [(purity_pos ρ).ne',M_ne_zero m]
  <;> ring

theorem badMass_nonneg (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hL:0<flatL ρ)(r0:ℝ):
    0≤badMass ρ r0:=by
  unfold badMass
  exact setIntegral_nonneg (badSet_measurable ρ r0)
    (fun z _=>(averageProb (flatProb ρ hρ hL) (flatU_memLp ρ hρ)).nonneg z)

theorem badMass_TV (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hL:0<flatL ρ)
    (r0:ℝ)(hr0:0<r0):
    badMass ρ r0*(1-flatKappa ρ/r0)≤
      TV (averageProb (flatProb ρ hρ hL) (flatU_memLp ρ hρ)).fn (flatU ρ):=by
  let u:=flatProb ρ hρ hL
  let a:=averageProb u (flatU_memLp ρ hρ)
  let d:=1-flatKappa ρ/r0
  let T:=badSet ρ r0
  have hT:=badSet_measurable ρ r0
  have hpoint(h:Phase m):
      d*T.indicator a.fn h≤(|a.fn h-u.fn h|+(a.fn h-u.fn h))/2:=by
    by_cases hh:h∈T
    · have hr:r0<shiftSize ρ h:=hh
      have hu:u.fn h≤(flatL ρ)⁻¹:=by
        change flatU ρ h≤_
        by_cases hz:h∈flatSet ρ <;> simp [flatU,indR,hz,inv_nonneg.mpr hL.le]
      have ha:a.fn h=M m^2*(((flatL ρ)⁻¹)^2*shiftSize ρ h):=by
        change averageDensity (flatU ρ) h=_
        rw [mean_flat_eq_shift ρ hL,shiftFlatEnergy_eq ρ hL]
      have hp: (flatL ρ)⁻¹≤(flatKappa ρ/r0)*a.fn h:=by
        rw [ha,flatKappa]
        have hEq : (flatL ρ/M m^2/r0)*(M m^2*(((flatL ρ)⁻¹)^2*shiftSize ρ h))=
            shiftSize ρ h/(flatL ρ*r0):=by
          field_simp [M_ne_zero m,hL.ne',hr0.ne']
        rw [hEq]
        apply (le_div_iff₀ (mul_pos hL hr0)).mpr
        rw [show (flatL ρ)⁻¹*(flatL ρ*r0)=r0 by field_simp [hL.ne']]
        exact hr.le
      have h':d*a.fn h≤a.fn h-u.fn h:=by
        unfold d
        linarith
      rw [Set.indicator_of_mem hh]
      exact h'.trans (by linarith [le_abs_self (a.fn h-u.fn h)])
    · rw [Set.indicator_of_notMem hh,mul_zero]
      linarith [neg_le_abs (a.fn h-u.fn h)]
  have hi : Integrable (fun h=>d*T.indicator a.fn h) ν:=
    ((integrable_indicator_iff hT).mpr a.integrable.integrableOn).const_mul _
  have hi' : Integrable (fun h=>(|a.fn h-u.fn h|+(a.fn h-u.fn h))/2) ν:=
    ((a.integrable.sub u.integrable).abs.add (a.integrable.sub u.integrable)).div_const _
  have hf:=integral_mono hi hi' hpoint
  have hD:Integrable (fun h=>a.fn h-u.fn h) ν:=a.integrable.sub u.integrable
  have hAbs:Integrable (fun h=>|a.fn h-u.fn h|) ν:=hD.abs
  rw [integral_const_mul,integral_indicator hT,integral_div,
    integral_add hAbs hD,integral_sub a.integrable u.integrable,
    a.mass,u.mass,sub_self,add_zero] at hf
  change d*badMass ρ r0≤(∫ h,|a.fn h-u.fn h|)/2 at hf
  unfold TV
  change badMass ρ r0*d≤(1/2)*(∫ h,|a.fn h-u.fn h|)
  rw [mul_comm (badMass ρ r0) d]
  linarith only [hf]

theorem shiftFlatEnergy_integrable (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hL:0<flatL ρ):
    Integrable (shiftFlatEnergy ρ) ν:=by
  let a:=averageProb (flatProb ρ hρ hL) (flatU_memLp ρ hρ)
  have he : shiftFlatEnergy ρ=fun h=>(M m^2)⁻¹*a.fn h:=by
    funext h
    change _=(M m^2)⁻¹*averageDensity (flatU ρ) h
    rw [mean_flat_eq_shift ρ hL,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (M_ne_zero m)),one_mul]
  rw [he]
  exact a.integrable.const_mul _

theorem good_flat_integral (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hL:0<flatL ρ)(r0:ℝ):
    (∫ h in (badSet ρ r0)ᶜ,shiftFlatEnergy ρ h)=
      (M m^2)⁻¹*(1-badMass ρ r0):=by
  let a:=averageProb (flatProb ρ hρ hL) (flatU_memLp ρ hρ)
  have hT:=badSet_measurable ρ r0
  have he(h:Phase m):shiftFlatEnergy ρ h=(M m^2)⁻¹*a.fn h:=by
    change _=(M m^2)⁻¹*averageDensity (flatU ρ) h
    rw [mean_flat_eq_shift ρ hL,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (M_ne_zero m)),one_mul]
  simp_rw [he,integral_const_mul]
  have h:=integral_add_compl hT a.integrable
  rw [a.mass] at h
  change badMass ρ r0+(∫ h in (badSet ρ r0)ᶜ,a.fn h)=1 at h
  rw [show (∫ h in (badSet ρ r0)ᶜ,a.fn h)=1-badMass ρ r0 by linarith]

theorem averaged_master (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ)(hL:0<flatL ρ)
    (r0 g0:ℝ)(hr0:0≤r0)(hg0:0≤g0)
    (hsq:g0^2=(r0^2+r0/M m)/2)(hg1:g0≤1):
    (1-g0)/2*(1-badMass ρ r0)≤2*etaRound ρ hρ i:=by
  let S:=(badSet ρ r0)ᶜ
  have hS:MeasurableSet S:=(badSet_measurable ρ r0).compl
  have he:=integrated_shift_error ρ hρ i hL
  have hf:=shiftFlatEnergy_integrable ρ hρ hL
  have hpt:∀ᵐ h ∂(Measure.restrict ν S), (1-g0)/2*shiftFlatEnergy ρ h≤shiftError ρ i h:=by
    filter_upwards [ae_restrict_mem hS] with h hh
    have hr:shiftSize ρ h≤r0:=le_of_not_gt (show ¬r0<shiftSize ρ h from hh)
    exact shift_penalty ρ hρ i hL r0 g0 hr0 hg0 hsq h hr
  have hh:=integral_mono_ae (hf.integrableOn.const_mul ((1-g0)/2)) he.1.integrableOn hpt
  rw [integral_const_mul,good_flat_integral ρ hρ hL r0] at hh
  have hnn:∀ᵐ h ∂ν,0≤shiftError ρ i h:=
    Eventually.of_forall fun _=>integral_nonneg fun _=>sq_nonneg _
  have hh2:=setIntegral_le_integral (s:=S) he.1 hnn
  have hp:=hh.trans (hh2.trans he.2)
  have hM:0<M m^2:=pow_pos (M_pos m) _
  have h' :=mul_le_mul_of_nonneg_left hp hM.le
  have hLeft: M m^2*((1-g0)/2*((M m^2)⁻¹*(1-badMass ρ r0)))=
      (1-g0)/2*(1-badMass ρ r0):=by field_simp [M_ne_zero m] <;> ring
  have hRight:M m^2*((M m^2)⁻¹*(2*etaRound ρ hρ i))=2*etaRound ρ hρ i:=by
    field_simp [M_ne_zero m]
  rw [hLeft,hRight] at h'
  exact h' 

theorem eps_small (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ)
    (δ:ℝ)(hδ:0≤δ)(hd:δ≤1/960)
    (he:epsRound ρ hρ i≤Real.sqrt ((8/3)*δ)+Real.sqrt 2*δ):
    epsRound ρ hρ i<1:=by
  have h1:Real.sqrt ((8/3)*δ)≤1/10:=by
    have h:=Real.sq_sqrt (show 0≤(8/3:ℝ)*δ by positivity)
    have h0:=Real.sqrt_nonneg ((8/3:ℝ)*δ)
    by_contra! hn
    nlinarith
  have h2:Real.sqrt 2≤2:=by nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  have h3:=mul_le_mul_of_nonneg_right h2 hδ
  linarith

/-- Fully physical dimension-independent explicit gap. No finite rank,
support, mean-energy, or purity hypothesis. -/
theorem uniform_shannon_gap :
    ∀(m:ℕ),0<m→∀ρ:DensitySpectrum m,WignerPositive ρ→
      ENNReal.ofReal ((m:ℝ)*Real.log (2*Real.pi)+1/4000)<shannon ρ:=by
  intro m hm ρ hρ
  by_contra! h
  let δ:ℝ:=1/4000
  have hd0:0≤δ:=by norm_num [δ]
  have hd:δ≤1/960:=by norm_num [δ]
  obtain ⟨hk,hb,ht⟩:=kl_rounding_budget ρ hρ δ hd0 h
  obtain ⟨i,hi⟩:=exists_large_weight ρ
  have hL:=flatL_pos ρ hρ δ hd0 hd hk hb
  have he:=eps_bound ρ hρ i hi δ hd0 hk hb ht
  have he0:0≤epsRound ρ hρ i:=norm_nonneg _
  have hη0:0≤etaRound ρ hρ i:=sq_nonneg _
  have hη:=eta_bound ρ hρ i hL (eps_small ρ hρ i δ hd0 hd he)
  have hz:=flat_Z_bounds ρ hρ δ hd0 hk hb
  have hd' :=flat_tv_integral_bound ρ hρ δ hd0 hk hb
  have htv:=mean_flat_TV ρ hρ i hi hL δ ht
  have hz0:0≤flatZ ρ:=mul_nonneg (k_pos ρ).le hL.le
  have he' : epsRound ρ hρ i≤Real.sqrt (6*δ)+Real.sqrt 2*δ:=by
    have h1:=Real.sqrt_le_sqrt (show (8/3:ℝ)*δ≤6*δ by linarith only [hd0])
    exact he.trans (add_le_add h1 (le_refl _))
  have hd'' : roundingD ρ≤Real.sqrt (6*flatZ ρ*δ)+12*δ:=by
    have hh:=Real.sqrt_le_sqrt (show (8/3:ℝ)*flatZ ρ*δ≤6*flatZ ρ*δ by nlinarith [mul_nonneg hz0 hd0])
    exact hd'.trans (add_le_add hh (by linarith only [hd0]))
  let a:=averageProb (flatProb ρ hρ hL) (flatU_memLp ρ hρ)
  let tv:=TV a.fn (flatU ρ)
  let k:=flatKappa ρ
  have hmetrics:=renyi_metrics δ δ (epsRound ρ hρ i) (etaRound ρ hρ i)
    (purity ρ) (flatZ ρ) (roundingD ρ) tv k hd0 (by norm_num [δ]) hd0 (by norm_num [δ])
    he0 he' hη0 hη ht (purity_pos ρ) hz0
    ((show -(24:ℝ)*δ≤-(32/3:ℝ)*δ by linarith only [hd0]).trans hz.1)
    (hz.2.trans (show (8/3:ℝ)*δ≤6*δ by linarith only [hd0]))
    hd'' htv (flatKappa_eq ρ)
  let r0:ℝ:=23/20
  let g0:=Real.sqrt ((r0^2+r0/M m)/2)
  have hg0:0≤g0:=Real.sqrt_nonneg _
  have hr0:0<r0:=by norm_num [r0]
  have hM:=M_ge_two hm
  have hg0sq:g0^2=(r0^2+r0/M m)/2:=Real.sq_sqrt
    (div_nonneg (add_nonneg (sq_nonneg _) (div_nonneg hr0.le (M_pos m).le)) (by norm_num))
  have hg1:g0≤1:=by
    have hh:r0/M m≤r0/2:=div_le_div_of_nonneg_left hr0.le (by norm_num) hM
    have hB:(r0^2+r0/2)/2≤1:=by norm_num [r0]
    have heq: g0^2≤1:=by rw [hg0sq];linarith
    nlinarith
  have hbad:=badMass_TV ρ hρ hL r0 hr0
  have hmaster:=averaged_master ρ hρ i hL r0 g0 hr0.le hg0 hg0sq hg1
  exact impossible_renyi_all (M m) (etaRound ρ hρ i) tv k g0 (badMass ρ r0) hM
    hmetrics.1 hmetrics.2.1 hmetrics.2.2 (badMass_nonneg ρ hρ hL r0) hbad
    hg0sq.le hmaster

#print axioms uniform_shannon_gap
end
end F16
