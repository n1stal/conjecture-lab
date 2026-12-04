module
public import F16Proof.LocalPairError
@[expose] public section
/-! Final literal countable physical density theorem at the stronger
constant 1/960 nats for every positive number of modes. -/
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
set_option maxHeartbeats 1200000

variable {m:ℕ}
local notation "ν" => (volume : Measure (Phase m))

theorem overlap_simple_bound (S:Set (Phase m))(hs:MeasurableSet S)(hfinite:ν S≠⊤)
    (hr:0<(ν S).toReal):overlap S≤(ν S).toReal:=by
  let r:ℝ:=(ν S).toReal
  letI : IsFiniteMeasure (Measure.restrict ν S) :=
    ⟨by simpa [Measure.restrict_apply MeasurableSet.univ] using lt_top_iff_ne_top.mpr hfinite⟩
  have hR:(∫ z in S,(1:ℝ))=r:=by
    rw [integral_const,smul_eq_mul,mul_one,measureReal_def,
      Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  have hpoint(z:Phase m):indicatorFourier S z≤r:=by
    let cf(w:Phase m):ℝ:=Real.cos (kernelAngle z w)
    have hm:Continuous cf:=by unfold cf kernelAngle;fun_prop
    have hi:Integrable cf (Measure.restrict ν S):=
      (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
        (Eventually.of_forall fun _=>by simpa [cf,Real.norm_eq_abs] using Real.abs_cos_le_one _)
    rw [indicatorFourier_cos S hs hfinite z,←hR]
    exact integral_mono hi (integrable_const 1) (fun _=>Real.cos_le_one _)
  have hMeas:=indicatorFourier_meas S hs hfinite
  have hSq:=indicatorFourier_memSq S hs hfinite
  have hLp:MemLp (indicatorFourier S) 2 ν:=
    (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mpr
      (by simpa [Real.norm_eq_abs,sq_abs] using hSq.1)
  have hi:Integrable (indicatorFourier S) (Measure.restrict ν S):=
    (hLp.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have h:=integral_mono hi (integrable_const r) hpoint
  rw [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter] at h
  unfold overlap
  apply (div_le_iff₀ hr).mpr
  simpa [r] using h

theorem local_fourier_impossible (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ)(h:Phase m)
    (he:epsRound ρ hρ i<(9/40)*coeffC ρ^2)(hc:coeffC ρ≤1/2)
    (hr:shiftSize ρ h=2/5):False:=by
  let S:=shiftSet ρ h
  let r:ℝ:=(ν S).toReal
  have hrEq:r=2/5:=(shiftSize_eq ρ h).trans hr
  have hrPos:0<r:=by rw [hrEq];norm_num
  let v:=indLp S (shiftSet_measurable ρ h) (shiftSet_finite ρ hρ h)
  let f:PhaseL2 m:=(pure_pair_complex_memLp ρ i h).toLp
    (fun z=>(shiftedPair (pureAmp (ρ.wave i)) h z:ℂ))
  let c:PhaseL2 m:=(flatP_pair_complex_memLp ρ hρ h).toLp
    (fun z=>(shiftedPair (flatP ρ) h z:ℂ))
  let U:=symU m
  have hcv:c=(coeffC ρ^2:ℝ) • v:=flatP_pair_scaled ρ hρ h
  have hf:U f=f:=pure_pair_fixed ρ i h
  have hg:overlap S≤r:=overlap_simple_bound S (shiftSet_measurable ρ h)
    (shiftSet_finite ρ hρ h) hrPos
  have hmap:U ((coeffC ρ^2:ℝ) • v)=(coeffC ρ^2:ℝ) • U v:=by
    change U ((↑(coeffC ρ^2):ℂ) • v)=_
    rw [map_smul]
    exact (RCLike.real_smul_eq_coe_smul (K:=ℂ) (coeffC ρ^2) (U v)).symm
  have hnorm:‖c-U c‖^2=coeffC ρ^4*(2*r*(1-overlap S)):=by
    rw [hcv,hmap,←smul_sub,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_pow,
      indicator_penalty S (shiftSet_measurable ρ h) (shiftSet_finite ρ hρ h) hrPos]
    ring
  have htri:‖c-U c‖≤2*‖f-c‖:=by
    have hh:=norm_add_le (c-f) (U f-U c)
    rw [hf] at hh
    have he':c-f+(f-U c)=c-U c:=by abel
    rw [he'] at hh
    have hn:‖f-U c‖=‖f-c‖:=by
      calc
        _ = ‖U f-U c‖ :=by rw [hf]
        _ = ‖U (f-c)‖ :=by rw [map_sub]
        _ = _ :=U.norm_map _
    rw [hn,norm_sub_rev c f] at hh
    linarith
  have hlocal:‖f-c‖≤(1+coeffC ρ)*epsRound ρ hρ i:=local_pair_error ρ hρ i h
  have hC:=c_pos ρ
  have hE:0≤epsRound ρ hρ i:=norm_nonneg _
  have h1:=mul_lt_mul_of_pos_left he (show 0<1+coeffC ρ by linarith)
  have h2:=mul_le_mul_of_nonneg_right (show 1+coeffC ρ≤3/2 by linarith)
    (show 0≤(9/40)*coeffC ρ^2 by positivity)
  have hu:‖c-U c‖<(27/40)*coeffC ρ^2:=by linarith
  have hl:(12/25:ℝ)*coeffC ρ^4≤‖c-U c‖^2:=by
    rw [hrEq] at hg hnorm
    have h:=mul_le_mul_of_nonneg_left (show (12/25:ℝ)≤2*(2/5)*(1-overlap S) by linarith)
      (show 0≤coeffC ρ^4 by positivity)
    rw [hnorm]
    exact (by simpa [mul_comm] using h)
  exact impossible_shannon_one (coeffC ρ) ‖c-U c‖ hC (norm_nonneg _) hu hl

theorem shannon_gap_one :
    ∀ρ:DensitySpectrum 1,WignerPositive ρ→
      ENNReal.ofReal ((1:ℝ)*Real.log (2*Real.pi)+1/960)<shannon ρ:=by
  intro ρ hρ
  by_contra! h
  let δ:ℝ:=1/960
  have hd0:0≤δ:=by norm_num [δ]
  have hd:δ≤1/960:=by norm_num [δ]
  obtain ⟨hk,hb,ht⟩:=kl_rounding_budget ρ hρ δ hd0 (by exact_mod_cast h)
  obtain ⟨i,hi⟩:=exists_large_weight ρ
  have he:=eps_bound ρ hρ i hi δ hd0 hk hb ht
  have he':=one_eps_constants ρ hρ i ht he
  obtain ⟨z,hz⟩:=exists_one_shift ρ hρ i he'.1 he'.2.1
  exact local_fourier_impossible ρ hρ i z he'.2.1 he'.2.2 hz

/-- The stronger universal natural-log Shannon gap, at actual physical
density scope for every finite positive number of modes. -/
theorem uniform_shannon_gap_960 :
    ∀(m:ℕ),0<m→∀ρ:DensitySpectrum m,WignerPositive ρ→
      ENNReal.ofReal ((m:ℝ)*Real.log (2*Real.pi)+1/960)<shannon ρ:=by
  intro m hm
  by_cases hh:m=1
  · subst m
    simpa using shannon_gap_one
  · exact shannon_gap_many m (by omega)

#print axioms uniform_shannon_gap_960
end
end F16
