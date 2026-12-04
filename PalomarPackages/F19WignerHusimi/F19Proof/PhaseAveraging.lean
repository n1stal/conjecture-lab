module
public import F19Proof.L1Translation
public import F19Proof.PhaseIntegral
@[expose] public section
namespace F19
noncomputable section
open MeasureTheory Complex Filter Set
open scoped BigOperators ENNReal Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 600000

def oscAbs {m:ℕ}(H:Phase m→ℂ)(i:Fin m)(ω θ:ℝ)(r:Phase m):ℝ:=
  |(rot (ω*(r i).2+θ)*H r).re|

theorem oscAbs_le {m:ℕ}(H:Phase m→ℂ)(i:Fin m)(ω θ:ℝ)(r:Phase m):
    oscAbs H i ω θ r≤‖H r‖:=abs_re_rot_le _ _

theorem oscAbs_integrable {m:ℕ}(H:Phase m→ℂ)(hH:Integrable H)(hc:Continuous H)
    (i:Fin m)(ω θ:ℝ):Integrable (oscAbs H i ω θ):=by
  have hcont:Continuous (oscAbs H i ω θ):=by
    unfold oscAbs
    exact (Complex.continuous_re.comp
      ((rot_continuous.comp ((continuous_const.mul (continuous_snd.comp (continuous_apply i))).add
        continuous_const)).mul hc)).abs
  apply hH.norm.mono' hcont.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun r=>by
    rw [Real.norm_of_nonneg (show 0≤oscAbs H i ω θ r from abs_nonneg _)]
    exact oscAbs_le _ _ _ _ _

theorem phase_prod_integrable {m:ℕ}(H:Phase m→ℂ)(hH:Integrable H)(hc:Continuous H)
    (i:Fin m)(ω:ℝ):Integrable (fun p:ℝ×Phase m=>oscAbs H i ω p.1 p.2)
      ((volume.restrict (Ioc 0 Real.pi)).prod volume):=by
  let μ:Measure ℝ:=volume.restrict (Ioc 0 Real.pi)
  have : IsFiniteMeasure μ := ⟨by simp [μ,Measure.restrict_apply,Real.volume_Ioc]⟩
  have hbound : Integrable (fun p:ℝ×Phase m=>(1:ℝ)*‖H p.2‖) (μ.prod volume):=
    (integrable_const (1:ℝ)).mul_prod hH.norm
  have hcont:Continuous (fun p:ℝ×Phase m=>oscAbs H i ω p.1 p.2):=by
    unfold oscAbs
    exact (Complex.continuous_re.comp
      ((rot_continuous.comp ((continuous_const.mul (continuous_snd.comp ((continuous_apply i).comp
        continuous_snd))).add continuous_fst)).mul (hc.comp continuous_snd))).abs
  apply hbound.mono' hcont.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p=>by
    rw [Real.norm_of_nonneg (show 0≤oscAbs H i ω p.1 p.2 from abs_nonneg _),one_mul]
    exact oscAbs_le _ _ _ _ _

theorem phase_avg_exact {m:ℕ}(H:Phase m→ℂ)(hH:Integrable H)(hc:Continuous H)
    (i:Fin m)(ω:ℝ):
    ∫ θ in (0:ℝ)..Real.pi,(∫ r:Phase m,oscAbs H i ω θ r)=
      2*(∫ r:Phase m,‖H r‖):=by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  rw [integral_integral_swap (phase_prod_integrable H hH hc i ω)]
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun r=>by
    change (∫ θ in Ioc 0 Real.pi,oscAbs H i ω θ r)=_
    rw [←intervalIntegral.integral_of_le Real.pi_pos.le]
    exact phase_integral_shifted (H r) (ω*(r i).2)

theorem phase_avg_lower {m:ℕ}(H:Phase m→ℂ)(hH:Integrable H)(hc:Continuous H)
    (i:Fin m)(ε:ℝ)(hε:0<ε):
    ∃ M:ℝ,0<M ∧ ∀ω:ℝ,M < |ω| →
      2/Real.pi*(∫ r:Phase m,‖H r‖)-ε ≤ ∫ r:Phase m,oscAbs H i ω 0 r:=by
  obtain ⟨δ,hδ,hsmall⟩:=l1_momentum_small H hH i ε hε
  refine ⟨Real.pi/δ,div_pos Real.pi_pos hδ,?_⟩
  intro ω hω
  have hw:ω≠0:=by
    intro hh; rw [hh,abs_zero] at hω
    exact (not_lt_of_ge (div_pos Real.pi_pos hδ).le) hω
  let J:ℝ:=∫ r:Phase m,oscAbs H i ω 0 r
  have hθ (θ:ℝ)(hθ:θ∈Icc 0 Real.pi):
      (∫ r:Phase m,oscAbs H i ω θ r)≤J+ε:=by
    let u:=momentumShift i (θ/ω)
    have ht:|θ/ω|<δ:=by
      rw [abs_div,abs_of_nonneg hθ.1]
      apply (div_lt_iff₀ (abs_pos.mpr hw)).2
      have h:= (div_lt_iff₀ hδ).1 hω
      linarith [hθ.2]
    have hd:=hsmall _ ht
    have hdiff:Integrable (fun r:Phase m=>‖H (r+u)-H r‖):=
      ((hH.comp_add_right u).sub hH).norm
    have hshift:Integrable (fun r:Phase m=>oscAbs H i ω 0 (r+u)):=
      (oscAbs_integrable H hH hc i ω 0).comp_add_right u
    have hpoint (r:Phase m):oscAbs H i ω θ r≤
        oscAbs H i ω 0 (r+u)+‖H (r+u)-H r‖:=by
      unfold oscAbs
      rw [show ((r+u) i).2=(r i).2+θ/ω from momentumShift_coordinate i _ r]
      have he:ω*((r i).2+θ/ω)+0=ω*(r i).2+θ:=by field_simp [hw]; ring
      rw [he,norm_sub_rev]
      exact abs_re_rot_diff _ _ _
    have hle:=integral_mono (oscAbs_integrable H hH hc i ω θ) (hshift.add hdiff) hpoint
    change (∫ r:Phase m,oscAbs H i ω θ r) ≤ ∫ r:Phase m,oscAbs H i ω 0 (r+u)+‖H (r+u)-H r‖ at hle
    rw [integral_add hshift hdiff,integral_add_right_eq_self (oscAbs H i ω 0) u] at hle
    exact hle.trans (by dsimp[J]; linarith)
  have hi : IntervalIntegrable (fun θ:ℝ=>∫ r:Phase m,oscAbs H i ω θ r) volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).2
      (phase_prod_integrable H hH hc i ω).integral_prod_left
  have hh := intervalIntegral.integral_mono_on Real.pi_pos.le hi
      (intervalIntegrable_const (c:=J+ε)) hθ
  rw [phase_avg_exact H hH hc i ω,intervalIntegral.integral_const] at hh
  simp only [sub_zero,smul_eq_mul] at hh
  have hle : 2*(∫ r:Phase m,‖H r‖)/Real.pi≤J+ε :=
    (div_le_iff₀ Real.pi_pos).2 (by linarith)
  have he:2/Real.pi*(∫ r:Phase m,‖H r‖)=2*(∫ r:Phase m,‖H r‖)/Real.pi:=by ring
  rw [he]
  dsimp[J] at hle
  linarith

end
end F19
