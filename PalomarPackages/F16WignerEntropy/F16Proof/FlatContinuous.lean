module
public import F16Proof.ShannonMany
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Topology.Order.IntermediateValue
@[expose] public section
/-! Actual L² convolution variation and continuity. -/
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

theorem convolution_lp_any {a b:Phase m→ℝ}(ha:MemLp a 2 ν)(hb:MemLp b 2 ν)(s:Phase m):
    convolution a b s=inner ℝ (ha.toLp a) (reflectLp s (hb.toLp b)) :=by
  rw [MeasureTheory.L2.inner_def]
  unfold convolution
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp,
    Lp.coeFn_compMeasurePreserving (hb.toLp b) (phase_reflect_preserving s),
    (phase_reflect_preserving s).quasiMeasurePreserving.ae hb.coeFn_toLp] with z h hz hz'
  rw [h,show reflectLp s (hb.toLp b) z=(hb.toLp b) (s-z) from hz,hz']
  simp [RCLike.inner_apply',mul_comm]

theorem convolution_sub_bound {a b:Phase m→ℝ}(ha:MemLp a 2 ν)(hb:MemLp b 2 ν)(s:Phase m):
    |convolution a a s-convolution b b s|≤
      ‖ha.toLp a-hb.toLp b‖*(‖ha.toLp a‖+‖hb.toLp b‖):=by
  rw [convolution_lp_any ha ha,convolution_lp_any hb hb]
  let A:=ha.toLp a
  let C:=hb.toLp b
  let R:=reflectLp s
  change |inner ℝ A (R A)-inner ℝ C (R C)|≤‖A-C‖*(‖A‖+‖C‖)
  have hEq:inner ℝ A (R A)-inner ℝ C (R C)=
      inner ℝ (A-C) (R A)+inner ℝ C (R (A-C)):=by
    rw [inner_sub_left,map_sub,inner_sub_right];ring
  rw [hEq]
  calc
    _ ≤ |inner ℝ (A-C) (R A)|+|inner ℝ C (R (A-C))| :=abs_add_le _ _
    _ ≤ ‖A-C‖*‖R A‖+‖C‖*‖R (A-C)‖ :=by
      rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
      exact add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = _ :=by rw [R.norm_map,R.norm_map];ring

theorem reflectLp_continuous (v:RealPhaseLp m):
    Continuous (fun s:Phase m=>reflectLp s v):=by
  let g(s:Phase m):C(Phase m,Phase m):=⟨fun z=>s-z,continuous_const.sub continuous_id⟩
  have hg:Continuous g:=by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_fst.sub continuous_snd
  have hp(s:Phase m):MeasurePreserving (g s) ν ν:=phase_reflect_preserving s
  have hc:=Continuous.compMeasurePreservingLp (f:=fun _:Phase m=>v) continuous_const hg hp
    (by norm_num : (2:ℝ≥0∞)≠⊤)
  exact hc

theorem convolution_continuous_any {a b:Phase m→ℝ}(ha:MemLp a 2 ν)(hb:MemLp b 2 ν):
    Continuous (convolution a b):=by
  have he:convolution a b=fun s=>inner ℝ (ha.toLp a) (reflectLp s (hb.toLp b)) :=
    funext (convolution_lp_any ha hb)
  rw [he]
  exact continuous_const.inner (reflectLp_continuous (hb.toLp b))

theorem shiftSize_continuous (ρ:DensitySpectrum m)(hρ:WignerPositive ρ):
    Continuous (shiftSize ρ):=
  (convolution_continuous_any (flatIndicator_memLp ρ hρ) (flatIndicator_memLp ρ hρ)).comp
    (continuous_id.const_smul (2:ℝ))

theorem phase_not_finite (hm:0<m):¬IsFiniteMeasure (volume:Measure (Phase m)):=by
  intro hf
  letI:=hf
  have ht:ν (Set.univ: Set (Phase m))≠⊤:=measure_ne_top _ _
  have hzero:ν (Set.univ: Set (Phase m))≠0:=Measure.measure_univ_ne_zero.mpr (NeZero.ne ν)
  have hpos:0<(ν (Set.univ: Set (Phase m))).toReal:=ENNReal.toReal_pos hzero ht
  have h:=integral_dilate_two (m:=m) (fun _:Phase m=>(1:ℝ))
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_def] at h
  have hM:=M_ge_two hm
  have hM2:M m^2≠0:=pow_ne_zero _ (M_ne_zero m)
  have h':(ν (Set.univ: Set (Phase m))).toReal*M m^2=(ν Set.univ).toReal:=by
    have hh:=congrArg (fun z:ℝ=>M m^2*z) h
    rw [←mul_assoc,mul_inv_cancel₀ hM2,one_mul] at hh
    simpa [mul_comm] using hh
  have hp:=mul_pos hpos (show 0<M m^2-1 by nlinarith)
  nlinarith

theorem shiftSize_exists_small (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hm:0<m)(r:ℝ)(hr:0<r):
    ∃ h:Phase m,shiftSize ρ h<r:=by
  by_contra! hh
  have hi:Integrable (shiftSize ρ) ν:=by
    unfold shiftSize
    exact (convolution_integrable_any (flatIndicator_integrable ρ hρ)
      (flatIndicator_integrable ρ hρ)).comp_smul (by norm_num : (2:ℝ)≠0)
  have hc:Integrable (fun _:Phase m=>r) ν:=hi.mono' aestronglyMeasurable_const
    (Eventually.of_forall fun z=>by simpa [Real.norm_eq_abs,abs_of_pos hr] using hh z)
  exact phase_not_finite hm ((integrable_const_iff_isFiniteMeasure hr.ne').mp hc)

theorem exists_shiftSize_eq (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hm:0<m)(r:ℝ)(hr:0<r)
    (hbig:∃ h:Phase m,r≤shiftSize ρ h):∃ h:Phase m,shiftSize ρ h=r:=
  mem_range_of_exists_le_of_exists_ge (shiftSize_continuous ρ hρ)
    (let ⟨h,hh⟩:=shiftSize_exists_small ρ hρ hm r hr;⟨h,hh.le⟩) hbig

end
end F16
