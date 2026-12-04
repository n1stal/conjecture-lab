module
public import F16Proof.MasterGap
@[expose] public section
/-! The stronger all-many-mode Shannon constant, using the identical
literal countable-spectrum and averaged Fourier proof. -/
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

theorem shannon_gap_many :
    ∀(m:ℕ),2≤m→∀ρ:DensitySpectrum m,WignerPositive ρ→
      ENNReal.ofReal ((m:ℝ)*Real.log (2*Real.pi)+1/960)<shannon ρ:=by
  intro m hm ρ hρ
  by_contra! h
  let δ:ℝ:=1/960
  have hd0:0≤δ:=by norm_num [δ]
  have hd:δ≤1/960:=by norm_num [δ]
  obtain ⟨hk,hb,ht⟩:=kl_rounding_budget ρ hρ δ hd0 h
  obtain ⟨i,hi⟩:=exists_large_weight ρ
  have hL:=flatL_pos ρ hρ δ hd0 hd hk hb
  have he:=eps_bound ρ hρ i hi δ hd0 hk hb ht
  have hη:=eta_bound ρ hρ i hL (eps_small ρ hρ i δ hd0 hd he)
  have hz:=flat_Z_bounds ρ hρ δ hd0 hk hb
  have hd' :=flat_tv_integral_bound ρ hρ δ hd0 hk hb
  have htv:=mean_flat_TV ρ hρ i hi hL δ ht
  have hz0:0≤flatZ ρ:=mul_nonneg (k_pos ρ).le hL.le
  let a:=averageProb (flatProb ρ hρ hL) (flatU_memLp ρ hρ)
  let tv:=TV a.fn (flatU ρ)
  let k:=flatKappa ρ
  have hmetrics:=shannon_metrics δ (epsRound ρ hρ i) (etaRound ρ hρ i)
    (purity ρ) (flatZ ρ) (roundingD ρ) tv k hd0 hd
    (norm_nonneg _) he (sq_nonneg _) hη ht (purity_pos ρ)
    hz0 hz.1 hz.2 hd' htv (flatKappa_eq ρ)
  let r0:ℝ:=121/100
  let g0:=Real.sqrt ((r0^2+r0/M m)/2)
  have hg0:0≤g0:=Real.sqrt_nonneg _
  have hr0:0<r0:=by norm_num [r0]
  have hM:4≤M m:=by
    unfold M
    exact le_trans (by norm_num : (4:ℝ)≤2^2) (pow_le_pow_right₀ (by norm_num) hm)
  have hg0sq:g0^2=(r0^2+r0/M m)/2:=Real.sq_sqrt
    (div_nonneg (add_nonneg (sq_nonneg _) (div_nonneg hr0.le (M_pos m).le)) (by norm_num))
  have hg1:g0≤1:=by
    have hh:r0/M m≤r0/4:=div_le_div_of_nonneg_left hr0.le (by norm_num) hM
    have hB:(r0^2+r0/4)/2≤1:=by norm_num [r0]
    have heq: g0^2≤1:=by rw [hg0sq];linarith
    nlinarith
  have hbad:=badMass_TV ρ hρ hL r0 hr0
  have hmaster:=averaged_master ρ hρ i hL r0 g0 hr0.le hg0 hg0sq hg1
  exact impossible_shannon_many (M m) (etaRound ρ hρ i) tv k g0 (badMass ρ r0) hM
    hmetrics.1 hmetrics.2.1 hmetrics.2.2 (badMass_nonneg ρ hρ hL r0) hbad
    hg0sq.le hmaster

#print axioms shannon_gap_many
end
end F16
