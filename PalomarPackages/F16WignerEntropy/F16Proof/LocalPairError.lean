module
public import F16Proof.FlatLocalPeak
@[expose] public section
/-! Uniform error control for the actual shifted product of the pure
Wigner amplitude and the unnormalised flat approximation. -/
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

theorem weighted_shift_norm {a b:Phase m→ℝ}{g:Phase m→Phase m}
    (ha:MemLp a 2 ν)(hp:MeasurePreserving g ν ν)(K:ℝ)(hK:0≤K)
    (hb:∀z,|b z|≤K)
    (ht:MemLp (fun z=>((b z*a (g z):ℝ):ℂ)) 2 ν):
    ‖ht.toLp (fun z=>((b z*a (g z):ℝ):ℂ))‖≤K*‖ha.toLp a‖:=by
  let A:=ha.toLp a
  let V:=Lp.compMeasurePreserving g hp A
  let W:RealPhaseLp m:=K • V
  have h:=Lp.norm_le_norm_of_ae_le (f:=ht.toLp (fun z=>((b z*a (g z):ℝ):ℂ))) (g:=W) (by
    filter_upwards [ht.coeFn_toLp,Lp.coeFn_smul K V,Lp.coeFn_compMeasurePreserving A hp,
      hp.quasiMeasurePreserving.ae ha.coeFn_toLp] with z hz hw hv ha'
    change ‖ht.toLp (fun z=>((b z*a (g z):ℝ):ℂ)) z‖≤‖W z‖
    rw [hz,show W z=(K • V z) from hw,hv]
    change ‖((b z*a (g z):ℝ):ℂ)‖≤‖K • A (g z)‖
    rw [show A (g z)=a (g z) from ha']
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,smul_eq_mul,abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _))
  unfold W V at h
  rw [norm_smul,Real.norm_of_nonneg hK,Lp.norm_compMeasurePreserving] at h
  exact h

theorem flatP_measurable (ρ:DensitySpectrum m):Measurable (flatP ρ):=
  measurable_const.mul (indR_meas _ (flatSet_measurable ρ))

theorem flatP_pair_complex_memLp (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(h:Phase m):
    MemLp (fun z=>(shiftedPair (flatP ρ) h z:ℂ)) 2 ν:=
  real_to_complex_memLp (shiftedPair_memLp (flatP_measurable ρ)
    (flatP_memLp ρ hρ) _ (c_pos ρ).le (flatP_bound ρ) h)

theorem flatP_shift_indicator (ρ:DensitySpectrum m)(h z:Phase m):
    shiftedPair (flatP ρ) h z=coeffC ρ^2*indR (shiftSet ρ h) z:=by
  by_cases h1:z+h∈flatSet ρ <;> by_cases h2:h-z∈flatSet ρ <;>
    simp [flatP,indR,shiftedPair,shiftSet,h1,h2,pow_two]

theorem flatP_pair_scaled (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(h:Phase m):
    (flatP_pair_complex_memLp ρ hρ h).toLp (fun z=>(shiftedPair (flatP ρ) h z:ℂ)) =
      (coeffC ρ^2:ℝ) • indLp (shiftSet ρ h) (shiftSet_measurable ρ h) (shiftSet_finite ρ hρ h):=by
  apply Lp.ext
  let v:=indLp (shiftSet ρ h) (shiftSet_measurable ρ h) (shiftSet_finite ρ hρ h)
  filter_upwards [(flatP_pair_complex_memLp ρ hρ h).coeFn_toLp,
    (indC_memLp (shiftSet ρ h) (shiftSet_measurable ρ h) (shiftSet_finite ρ hρ h)).coeFn_toLp,
    Lp.coeFn_smul (coeffC ρ^2:ℝ) v] with z hz hv hs
  rw [hz,hs]
  change (shiftedPair (flatP ρ) h z:ℂ)=(coeffC ρ^2:ℝ) • v z
  rw [show v z=indC (shiftSet ρ h) z from hv,flatP_shift_indicator ρ h]
  by_cases hz':z∈shiftSet ρ h <;> simp [indR,indC,hz',Complex.real_smul]

theorem local_pair_error (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(i:ℕ)(h:Phase m):
    ‖(pure_pair_complex_memLp ρ i h).toLp (fun z=>(shiftedPair (pureAmp (ρ.wave i)) h z:ℂ))-
      (flatP_pair_complex_memLp ρ hρ h).toLp (fun z=>(shiftedPair (flatP ρ) h z:ℂ))‖≤
      (1+coeffC ρ)*epsRound ρ hρ i:=by
  let a:=pureAmp (ρ.wave i)
  let p:=flatP ρ
  let d(z:Phase m):ℝ:=a z-p z
  let g(z:Phase m):Phase m:=z+h
  let k(z:Phase m):Phase m:=h-z
  have hg:MeasurePreserving g ν ν:=measurePreserving_add_right ν h
  have hk:MeasurePreserving k ν ν:=phase_reflect_preserving h
  have ham:Measurable a:=pureAmp_measurable (ρ.wave_meas i)
  have hpm:Measurable p:=flatP_measurable ρ
  have hd:MemLp d 2 ν:=(pureAmp_memLp ρ i).sub (flatP_memLp ρ hρ)
  have hdLp:hd.toLp d=pureLp ρ i-flatPLp ρ hρ:=by
    apply Lp.ext
    filter_upwards [hd.coeFn_toLp,Lp.coeFn_sub (pureLp ρ i) (flatPLp ρ hρ),
      (pureAmp_memLp ρ i).coeFn_toLp,(flatP_memLp ρ hρ).coeFn_toLp] with z hz hh ha hp
    rw [hz,hh]
    change d z=pureLp ρ i z-flatPLp ρ hρ z
    rw [show pureLp ρ i z=a z from ha,show flatPLp ρ hρ z=p z from hp]
  have hab:∀z,|a (k z)|≤1:=fun z=>pureAmp_abs_bound (ρ.wave_mem i) (ρ.wave_sq i) (k z)
  have hpb:∀z,|p (g z)|≤coeffC ρ:=fun z=>flatP_bound ρ (g z)
  let t1(z:Phase m):ℂ:=(a (k z)*d (g z):ℝ)
  let t2(z:Phase m):ℂ:=(p (g z)*d (k z):ℝ)
  have h1:MemLp t1 2 ν:=real_to_complex_memLp
    (bounded_product_memLp (ham.comp hk.measurable) ((ham.sub hpm).comp hg.measurable)
      (hd.comp_measurePreserving hg) 1 (by norm_num) hab)
  have h2:MemLp t2 2 ν:=real_to_complex_memLp
    (bounded_product_memLp (hpm.comp hg.measurable) ((ham.sub hpm).comp hk.measurable)
      (hd.comp_measurePreserving hk) _ (c_pos ρ).le hpb)
  let F:PhaseL2 m:=(pure_pair_complex_memLp ρ i h).toLp (fun z=>(shiftedPair a h z:ℂ))
  let C:PhaseL2 m:=(flatP_pair_complex_memLp ρ hρ h).toLp (fun z=>(shiftedPair p h z:ℂ))
  let T1:=h1.toLp t1
  let T2:=h2.toLp t2
  have hsum:F-C=T1+T2:=by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub F C,Lp.coeFn_add T1 T2,
      (pure_pair_complex_memLp ρ i h).coeFn_toLp,(flatP_pair_complex_memLp ρ hρ h).coeFn_toLp,
      h1.coeFn_toLp,h2.coeFn_toLp] with z hz hh hf hc ht1 ht2
    rw [hz,hh]
    change F z-C z=T1 z+T2 z
    rw [show F z=(shiftedPair a h z:ℂ) from hf,show C z=(shiftedPair p h z:ℂ) from hc,
      show T1 z=t1 z from ht1,show T2 z=t2 z from ht2]
    unfold shiftedPair t1 t2 d g k
    push_cast
    ring
  have hb1:=weighted_shift_norm hd hg 1 (by norm_num) hab h1
  have hb2:=weighted_shift_norm hd hk (coeffC ρ) (c_pos ρ).le hpb h2
  rw [hdLp] at hb1 hb2
  change ‖T1‖≤1*epsRound ρ hρ i at hb1
  change ‖T2‖≤coeffC ρ*epsRound ρ hρ i at hb2
  change ‖F-C‖≤_
  rw [hsum]
  exact (norm_add_le T1 T2).trans (by linarith)

end
end F16
