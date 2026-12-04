module
public import F16Proof.HellRounding
@[expose] public section
/-! Failure of the physical Rényi power-moment inequality produces the
actual Hellinger budget, hence the same dimension-independent obstruction. -/
namespace F16
noncomputable section
open MeasureTheory Filter Set Complex
open scoped ENNReal BigOperators RealInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {m:ℕ}
local notation "ν" => (volume : Measure (Phase m))

theorem renyi_hell_budget (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(α:ℝ)
    (hα:1<α)(hα':α<2)
    (h:ENNReal.ofReal (Real.exp ((1-α)*((m:ℝ)*Real.log (2*Real.pi)+(2-α)/4000)))≤
      renyiIntegral ρ α):
    (∫ z,hellProfile ρ z)≤1/4000 ∧ 1-(1/4000:ℝ)≤purity ρ:=by
  let r:=α-1
  let b:=2-α
  let t:=purity ρ
  let a:=affinity ρ α
  let base:ℝ:=(m:ℝ)*Real.log (2*Real.pi)
  have hr:0<r:=by unfold r;linarith
  have hb:0<b:=by unfold b;linarith
  have hr1:r<1:=by unfold r;linarith
  have hb1:b<1:=by unfold b;linarith
  have hdef:=affinity_deficit_integral ρ hρ α hα hα'
  change min r b*(∫ z,hellProfile ρ z)≤1-a at hdef
  have hH0:0≤∫ z,hellProfile ρ z:=integral_nonneg (hellProfile_nonneg ρ hρ)
  have ha0:0≤a:=affinity_nonneg ρ hρ α
  have ht0:0<t:=purity_pos ρ
  have ht1:t≤1:=purity_le_one ρ
  have ha1:a≤1:=by
    have hn:=mul_nonneg (le_min hr.le hb.le) hH0
    linarith
  rw [renyi_affinity_identity ρ hρ α hα.le hα'.le] at h
  have hf:=renyiFactor_pos ρ α
  have hv:= (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hf.le ha0)).mp h
  change Real.exp ((1-α)*(base+b/4000))≤renyiFactor ρ α*a at hv
  have ha:0<a:=pos_of_mul_pos_right ((Real.exp_pos _).trans_le hv) hf.le
  have hlog:=Real.log_le_log (Real.exp_pos _) hv
  rw [Real.log_exp,Real.log_mul hf.ne' ha.ne',renyiFactor_log] at hlog
  change (1-α)*(base+b/4000)≤(1-α)*(base-Real.log t)+Real.log a at hlog
  have hnT:=Real.log_nonpos ht0.le ht1
  have hnA:=Real.log_nonpos ha.le ha1
  have htlog:-(b/4000)≤Real.log t:=by
    by_contra! hh
    have hm:=mul_lt_mul_of_pos_left hh hr
    unfold r at hm
    nlinarith
  have htB:1-(1/4000:ℝ)≤t:=by
    linarith [Real.log_le_sub_one_of_pos ht0]
  have halog:-(r*b/4000)≤Real.log a:=by
    have hm:=mul_nonpos_of_nonneg_of_nonpos hr.le hnT
    unfold r at hm ⊢
    nlinarith
  have hval:1-a≤r*b/4000:=by
    have hp:=Real.exp_le_exp.mpr halog
    rw [Real.exp_log ha] at hp
    linarith [Real.add_one_le_exp (-(r*b/4000))]
  have hH : (∫ z,hellProfile ρ z)≤1/4000:=by
    by_cases hbr:r≤b
    · rw [min_eq_left hbr] at hdef
      have hh:r*(∫ z,hellProfile ρ z)≤r*(1/4000:ℝ):=by
        have hm:=mul_le_mul_of_nonneg_left hb1.le hr.le
        linarith
      exact (mul_le_mul_iff_right₀ hr).mp hh
    · rw [min_eq_right (le_of_not_ge hbr)] at hdef
      have hh:b*(∫ z,hellProfile ρ z)≤b*(1/4000:ℝ):=by
        have hm:=mul_le_mul_of_nonneg_left hr1.le hb.le
        linarith
      exact (mul_le_mul_iff_right₀ hb).mp hh
  exact ⟨hH,htB⟩

theorem hell_budget_impossible (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hm:0<m)
    (hH:(∫ z,hellProfile ρ z)≤1/4000)(ht:1-(1/4000:ℝ)≤purity ρ):False:=by
  let δ:ℝ:=1/4000
  have hd0:0≤δ:=by norm_num [δ]
  have hd:δ≤1/960:=by norm_num [δ]
  have hk:=hellProfile_integrable ρ hρ
  obtain ⟨i,hi⟩:=exists_large_weight ρ
  have hL:=hell_flatL_pos ρ hρ δ hd0 hd hk hH
  have he:=eps_bound_hell ρ hρ i hi δ hd0 hk hH ht
  have hη:=eta_bound ρ hρ i hL (by
    have h1:Real.sqrt (6*δ)≤1/10:=by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤1/10)).mp
      rw [Real.sq_sqrt (by positivity)]
      norm_num [δ]
    have h2:Real.sqrt 2≤2:=by
      nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
    have h3:=mul_le_mul_of_nonneg_right h2 hd0
    exact (he.trans (add_le_add h1 h3)).trans_lt (by norm_num [δ]))
  have hz:=hell_flat_Z_bounds ρ hρ δ hd0 hk hH
  have hd' :=hell_flat_tv_integral_bound ρ hρ δ hd0 hk hH
  have htv:=mean_flat_TV ρ hρ i hi hL δ ht
  have hz0:0≤flatZ ρ:=mul_nonneg (k_pos ρ).le hL.le
  let a:=averageProb (flatProb ρ hρ hL) (flatU_memLp ρ hρ)
  let tv:=TV a.fn (flatU ρ)
  let k:=flatKappa ρ
  have hmetrics:=renyi_metrics δ δ (epsRound ρ hρ i) (etaRound ρ hρ i)
    (purity ρ) (flatZ ρ) (roundingD ρ) tv k hd0 (by norm_num [δ]) hd0 (by norm_num [δ])
    (norm_nonneg _) he (sq_nonneg _) hη ht (purity_pos ρ) hz0 hz.1 hz.2
    hd' htv (flatKappa_eq ρ)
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
    have heq:g0^2≤1:=by rw [hg0sq];linarith
    nlinarith
  have hbad:=badMass_TV ρ hρ hL r0 hr0
  have hmaster:=averaged_master ρ hρ i hL r0 g0 hr0.le hg0 hg0sq hg1
  exact impossible_renyi_all (M m) (etaRound ρ hρ i) tv k g0 (badMass ρ r0) hM
    hmetrics.1 hmetrics.2.1 hmetrics.2.2 (badMass_nonneg ρ hρ hL r0) hbad hg0sq.le hmaster

theorem renyi_gap_high (ρ:DensitySpectrum m)(hρ:WignerPositive ρ)(hm:0<m)
    (α:ℝ)(hα:1<α)(hα':α<2):
    renyiIntegral ρ α<ENNReal.ofReal (Real.exp ((1-α)*((m:ℝ)*Real.log (2*Real.pi)+(2-α)/4000))):=by
  by_contra! h
  have hB:=renyi_hell_budget ρ hρ α hα hα' h
  exact hell_budget_impossible ρ hρ hm hB.1 hB.2

#print axioms renyi_gap_high
end
end F16
