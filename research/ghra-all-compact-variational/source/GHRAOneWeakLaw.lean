module
public import GHRAOneFiniteIID
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Set Finset Filter
open scoped BigOperators Topology Classical ENNReal

variable {K : Set ℂ}

/-- Tail of an arbitrary integrable real variable (not a second-moment
hypothesis). Its integral vanishes as the cutoff grows. -/
def tailAbs (f:K→ℝ) (R:ℝ) : K→ℝ :=
  {x:K | R≤|f x|}.indicator (fun x=>|f x|)

theorem tailAbs_integrable {μ:Measure K} {f:K→ℝ} (hf:Measurable f)
    (hi:Integrable f μ) (R:ℝ) : Integrable (tailAbs f R) μ :=
  hi.abs.indicator (measurableSet_le measurable_const (continuous_abs.measurable.comp hf))

theorem tailAbs_nonneg (f:K→ℝ) (R:ℝ) (x:K) : 0≤tailAbs f R x := by
  unfold tailAbs
  by_cases h:R≤|f x| <;> simp [Set.indicator,h]

theorem tailAbs_tendsto {μ:Measure K} {f:K→ℝ} (hf:Measurable f) (hi:Integrable f μ)
    {ρ:ℝ} (hρ:0<ρ) :
    Tendsto (fun n:ℕ=>∫ x,tailAbs f (ρ*((n:ℝ)+1)) x ∂μ) atTop (𝓝 0) := by
  have hlim (x:K) : Tendsto (fun n:ℕ=>tailAbs f (ρ*((n:ℝ)+1)) x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩:=exists_nat_gt (|f x|/ρ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hc:(N:ℝ)≤n:=by exact_mod_cast hn
    have hsmall : |f x| < ρ*((n:ℝ)+1) := by
      have hh:=(div_lt_iff₀ hρ).mp hN
      nlinarith [mul_nonneg hρ.le (sub_nonneg.mpr hc)]
    simp [tailAbs,Set.indicator,not_le.mpr hsmall]
  have hdom (n:ℕ) : ∀ᵐ x ∂μ, ‖tailAbs f (ρ*((n:ℝ)+1)) x‖≤|f x| := by
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (tailAbs_nonneg _ _ _)]
    unfold tailAbs
    by_cases hx:ρ*((n:ℝ)+1)≤|f x| <;> simp [Set.indicator,hx,abs_nonneg]
  have h := tendsto_integral_of_dominated_convergence (fun x=>|f x|)
      (fun n=>(tailAbs_integrable hf hi (ρ*((n:ℝ)+1))).aestronglyMeasurable)
      hi.abs hdom (ae_of_all _ hlim)
  simpa using h

theorem tailAbs_markov {μ:Measure K} {f:K→ℝ} (hf:Measurable f)
    (hi:Integrable f μ) {R:ℝ} (hR:0<R) :
    R*μ.real {x:K | R≤|f x|} ≤ ∫ x,tailAbs f R x ∂μ := by
  have h:=mul_meas_ge_le_integral_of_nonneg
    (μ:=μ) (Eventually.of_forall (tailAbs_nonneg f R))
    (tailAbs_integrable hf hi R) R
  have he : {x:K | R≤tailAbs f R x}={x:K | R≤|f x|} := by
    ext x
    by_cases hx:R≤|f x| <;> simp [tailAbs,Set.indicator,hx,not_le.mpr hR]
  rw [he] at h
  exact h

/-- The maximum of n iid integrable samples is o(n) in probability.
The union estimate is over literal finite coordinates. -/
theorem finite_max_sublinear (μ : Measure K) [IsProbabilityMeasure μ]
    (f:K→ℝ) (hf:Measurable f) (hi:Integrable f μ) {ρ:ℝ} (hρ:0<ρ) :
    Tendsto (fun n:ℕ=>(finiteIID μ n).real
      {z | ∃ i:Fin n, ρ*((n:ℝ)+1)≤|f (z i)|}) atTop (𝓝 0) := by
  have hbound (n:ℕ) :
      (finiteIID μ n).real {z | ∃ i:Fin n,ρ*((n:ℝ)+1)≤|f (z i)|} ≤
        (∫ x,tailAbs f (ρ*((n:ℝ)+1)) x ∂μ)/ρ := by
    let A : Set K := {x | ρ*((n:ℝ)+1)≤|f x|}
    have hA : MeasurableSet A := measurableSet_le measurable_const (continuous_abs.measurable.comp hf)
    let S := fun i:Fin n=>(fun z:Fin n→K=>z i) ⁻¹' A
    have he : {z:Fin n→K | ∃i:Fin n,ρ*((n:ℝ)+1)≤|f (z i)|}=⋃ i,S i := by
      ext z
      simp [S,A]
    rw [he]
    have hsum:=measureReal_iUnion_fintype_le (μ:=finiteIID μ n) S
    have hprob (i:Fin n) : (finiteIID μ n).real (S i)=μ.real A := by
      calc
        (finiteIID μ n).real (S i) =
            (Measure.map (fun z : Fin n→K=>z i) (finiteIID μ n)).real A :=
          (map_measureReal_apply (μ:=finiteIID μ n) (measurable_pi_apply i) hA).symm
        _ = μ.real A := by rw [(finite_eval μ i).map_eq]
    simp_rw [hprob] at hsum
    simp [nsmul_eq_mul] at hsum
    have htail:=tailAbs_markov hf hi (show 0<ρ*((n:ℝ)+1) by positivity)
    change ρ*((n:ℝ)+1)*μ.real A≤_ at htail
    apply hsum.trans
    rw [le_div_iff₀ hρ]
    have ha : 0≤μ.real A:=measureReal_nonneg
    nlinarith [mul_nonneg hρ.le ha]
  have hlim : Tendsto (fun n:ℕ => (∫ x,tailAbs f (ρ*((n:ℝ)+1)) x ∂μ)/ρ) atTop (𝓝 0) := by
    simpa using (tailAbs_tendsto hf hi hρ).div_const ρ
  apply Metric.tendsto_nhds.2
  intro a ha
  filter_upwards [hlim.eventually_lt_const ha] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact (hbound n).trans_lt hn

private def truncated (f:K→ℝ) (R:ℝ) : K→ℝ :=
  {x:K | |f x|<R}.indicator f

private theorem truncated_meas (f:K→ℝ) (hf:Measurable f) (R:ℝ) :
    Measurable (truncated f R) :=
  hf.indicator (measurableSet_lt (continuous_abs.measurable.comp hf) measurable_const)

private theorem truncated_integrable {μ:Measure K} {f:K→ℝ}
    (hf:Measurable f) (hi:Integrable f μ) (R:ℝ) :
    Integrable (truncated f R) μ :=
  hi.indicator (measurableSet_lt (continuous_abs.measurable.comp hf) measurable_const)

private theorem truncated_bound (f:K→ℝ) {R:ℝ} (hR:0≤R) (x:K) :
    |truncated f R x|≤R := by
  by_cases hx:|f x|<R
  · simpa [truncated,Set.indicator,hx] using hx.le
  · simp [truncated,Set.indicator,hx,hR]

private theorem trunc_error (f:K→ℝ) (R:ℝ) (x:K) :
    |f x-truncated f R x|=tailAbs f R x := by
  by_cases hx:|f x|<R
  · simp [truncated,tailAbs,Set.indicator,hx,not_le.mpr hx]
  · simp [truncated,tailAbs,Set.indicator,hx,le_of_not_gt hx]

/-- Finite-sample weak law with merely integrable real data.
First truncate the function, control the mean of the discarded tail
by Markov, and use the exact pair-factorized second moment only for
the bounded centered truncation. -/
theorem finite_weak_law (μ:Measure K) [IsProbabilityMeasure μ]
    (f:K→ℝ) (hf:Measurable f) (hi:Integrable f μ) {η:ℝ} (hη:0<η) :
    Tendsto (fun n:ℕ=>(finiteIID μ n).real
      {z | η≤|(∑ i:Fin n,f (z i))/(n:ℝ) - ∫ x,f x ∂μ|}) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro a ha
  let d:ℝ:=η/3
  have hd:0<d:=by dsimp [d]; positivity
  have hl:=tailAbs_tendsto hf hi (show (0:ℝ)<1 by norm_num)
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hl.eventually_lt_const
    (show 0<min d (a*d/2) by positivity))
  let R:ℝ:=(N:ℝ)+1
  let g:=truncated f R
  let c:=∫ x,g x ∂μ
  let m:=∫ x,f x ∂μ
  let h:=fun x:K=>g x-c
  let b:=fun x:K=>|f x-g x|
  let E:=∫ x,b x ∂μ
  have hg : Measurable g:=truncated_meas f hf R
  have hgi : Integrable g μ:=truncated_integrable hf hi R
  have hbi : Integrable b μ:=(hi.sub hgi).abs
  have hbm : Measurable b:=continuous_abs.measurable.comp (hf.sub hg)
  have heq : E=∫ x,tailAbs f R x ∂μ:=by unfold E b g; simp_rw [trunc_error]
  have hE : E<min d (a*d/2):=by rw [heq]; simpa [R] using hN N le_rfl
  have hEd : E<d:=hE.trans_le (min_le_left _ _)
  have hEa : E<a*d/2:=hE.trans_le (min_le_right _ _)
  have hmc : |m-c|≤E := by
    dsimp only [m,c,E,b]
    rw [←integral_sub hi hgi]
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ:=μ) (fun x=>f x-g x)
  have hhm : Measurable h:=hg.sub measurable_const
  have hhi : Integrable h μ:=hgi.sub (integrable_const c)
  have hhmean : (∫ x,h x ∂μ)=0 := by
    dsimp [h,c]
    rw [integral_sub hgi (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]
  have hh2 : Integrable (fun x=>h x^2) μ := by
    apply (integrable_const ((R+|c|)^2)).mono' (hhm.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    have hB : |h x|≤R+|c| := by
      dsimp only [h]
      have hgB : |g x|≤R := truncated_bound f (by dsimp [R]; positivity) x
      linarith [abs_sub (g x) c]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  let V:=∫ x,h x^2 ∂μ
  have hv := tendsto_const_div_atTop_nhds_zero_nat V
  filter_upwards [eventually_gt_atTop 0,
      hv.eventually_lt_const (show 0<a*d^2/2 by positivity)] with n hn hvn
  let P:=finiteIID μ n
  let A : Set (Fin n→K):={z | d≤finiteAverage n b z}
  let B : Set (Fin n→K):={z | d^2≤finiteAverage n h z^2}
  let C : Set (Fin n→K):={z | η≤|finiteAverage n f z-m|}
  have hAB : C⊆A∪B := by
    intro z hz
    by_contra hnAB
    have ha0 : finiteAverage n b z<d := lt_of_not_ge (fun hh=>hnAB (Or.inl hh))
    have hb0 : finiteAverage n h z^2<d^2 := lt_of_not_ge (fun hh=>hnAB (Or.inr hh))
    have habs : |finiteAverage n h z|<d := by
      by_contra hbad
      have hbad' : d≤|finiteAverage n h z| := le_of_not_gt hbad
      nlinarith [sq_abs (finiteAverage n h z),mul_nonneg (sub_nonneg.mpr hbad')
        (show 0≤|finiteAverage n h z|+d by positivity)]
    have h1 : |finiteAverage n f z-finiteAverage n g z|≤finiteAverage n b z := by
      rw [←finiteAverage_sub]
      exact finiteAverage_abs_le n (fun x=>f x-g x) z
    have h2 : finiteAverage n h z=finiteAverage n g z-c := by
      dsimp only [h]
      rw [finiteAverage_sub,finiteAverage_const hn]
    have h3 : |finiteAverage n f z-m|≤
        |finiteAverage n f z-finiteAverage n g z|+|finiteAverage n h z|+|m-c| := by
      rw [h2]
      have htri := abs_add_le
        (finiteAverage n f z-finiteAverage n g z + (finiteAverage n g z-c)) (c-m)
      rw [show finiteAverage n f z-finiteAverage n g z +
          (finiteAverage n g z-c)+(c-m)=finiteAverage n f z-m by ring,
        abs_sub_comm c m] at htri
      linarith [abs_add_le (finiteAverage n f z-finiteAverage n g z) (finiteAverage n g z-c)]
    change η≤|finiteAverage n f z-m| at hz
    dsimp [d] at *
    linarith
  have hA : d*P.real A≤E := by
    have ht := mul_meas_ge_le_integral_of_nonneg
      (μ:=P) (f:=finiteAverage n b)
      (Eventually.of_forall (fun z=>by unfold finiteAverage b; positivity))
      (finiteAverage_integrable μ n b hbi) d
    rw [integral_finiteAverage μ hn b hbm hbi] at ht
    exact ht
  have hmom:=finiteAverage_center_sq μ hn h hhm hhi hh2 hhmean
  have hB : d^2*P.real B≤V/(n:ℝ) := by
    have ht := mul_meas_ge_le_integral_of_nonneg
      (μ:=P) (f:=fun z=>finiteAverage n h z^2)
      (Eventually.of_forall (fun _=>sq_nonneg _)) hmom.1 (d^2)
    rw [hmom.2] at ht
    exact ht
  have haA : P.real A<a/2 := by
    have hh : d*P.real A<d*(a/2) := by linarith
    exact lt_of_mul_lt_mul_left hh hd.le
  have haB : P.real B<a/2 := by
    have hh : d^2*P.real B<d^2*(a/2) := by linarith
    exact lt_of_mul_lt_mul_left hh (sq_nonneg d)
  have hh : P.real C<a :=
    (measureReal_mono hAB).trans_lt ((measureReal_union_le A B).trans_lt (by linarith))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact hh

end GHRAOne
