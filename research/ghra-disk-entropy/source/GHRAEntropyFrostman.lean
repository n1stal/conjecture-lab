module
public import GHRAEntropyAmbient
public import GHRAEntropyUniformBalls
public import GHRAAllPotential
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Metric
open scoped Topology Classical ENNReal
variable {K : Set ℂ}

/-- The same actual support viewed in the ambient plane. -/
def ambientMeasureSupport (μ : Measure K) : Set ℂ :=
  Subtype.val '' μ.support

private theorem ambientMeasureSupport_compact (hK : IsCompact K) (μ : Measure K) :
    IsCompact (ambientMeasureSupport μ) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (Measure.isClosed_support (μ:=μ)).isCompact.image continuous_subtype_val

private theorem ambientMeasureSupport_nonempty (μ : Measure K) [IsProbabilityMeasure μ] :
    (ambientMeasureSupport μ).Nonempty := by
  have hμ : μ≠0 := by
    intro h
    have h1 := measure_univ (μ:=μ)
    rw [h] at h1
    simp at h1
  exact (Measure.nonempty_support hμ).image Subtype.val

/-- The almost-everywhere equilibrium identity forces a lower bound for
ALL continuous truncated potentials on the support itself, not merely
almost everywhere. This is the lower side of the support argument. -/
private theorem equilibrium_support_trunc_lower (hK : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] (I : ℝ)
    (hEq : ∀ᵐ x ∂μ, extendedLogPotential μ x=(I:EReal)) (R : ℕ) :
    ∀ x∈μ.support, I ≤ ambientTruncPotential μ R (x:ℂ) := by
  have hclosed : IsClosed {x : K | I ≤ truncPotential μ R x} :=
    isClosed_le continuous_const (continuous_truncPotential_anchor hK μ R)
  have hae : {x:K | I ≤ truncPotential μ R x} ∈ ae μ := by
    filter_upwards [hEq] with x hx
    have hl := extendedLogPotential_le_trunc μ R x
    rw [hx] at hl
    exact EReal.coe_le_coe_iff.mp hl
  intro x hx
  change I≤truncPotential μ R x
  exact (Measure.support_subset_of_isClosed (μ:=μ) hclosed hae) hx

/-- The logarithm of a positive truncation respects multiplicative distance
comparison by a factor at most one, independently of truncation level. -/
private theorem log_max_mul_lower {u v e q : ℝ} (he : 0<e) (hq : 0<q)
    (hq1 : q≤1) (h : q*v≤u) :
    Real.log (max v e)+Real.log q ≤ Real.log (max u e) := by
  have hmax : q*max v e≤max u e := by
    rw [mul_max_of_nonneg v e hq.le]
    apply max_le
    · exact h.trans (le_max_left _ _)
    · exact (mul_le_of_le_one_left he.le hq1).trans (le_max_right _ _)
  have hm : 0<max v e := he.trans_le (le_max_right _ _)
  have hl := Real.log_le_log (mul_pos hq hm) hmax
  rw [Real.log_mul hq.ne' hm.ne',add_comm] at hl
  exact hl

/-- Uniform lower bound in a collar of the actual support, valid for ALL
truncations at once. Nearby rows lose at most log 2 on a small ball and
arbitrarily little elsewhere by comparison with a nearest support point. -/
theorem equilibrium_near_support_trunc_lower (hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] [NullSingletonClass μ] (I : ℝ)
    (hEq : ∀ᵐ x ∂μ, extendedLogPotential μ x=(I:EReal)) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ z:ℂ, Metric.infDist z (ambientMeasureSupport μ)≤δ →
      ∀ R:ℕ, I-ε ≤ ambientTruncPotential μ R z := by
  have hlog2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  let η : ℝ := ε/(2*(Real.log 2+1))
  have hη : 0<η := div_pos hε (by positivity)
  obtain ⟨a,ha,hballs⟩:=atomless_uniform_small_balls hK μ η hη
  let q : ℝ := Real.exp (-ε/2)
  have hq : 0<q := Real.exp_pos _
  have hq1 : q<1 := by
    change Real.exp (-ε/2)<1
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hqlog : Real.log q= -ε/2 := Real.log_exp _
  let δ := a*(1-q)
  have hδ : 0<δ := mul_pos ha (sub_pos.mpr hq1)
  refine ⟨δ,hδ,?_⟩
  intro z hz R
  obtain ⟨w,hw,hdw⟩ := (ambientMeasureSupport_compact hK μ).exists_infDist_eq_dist
    (ambientMeasureSupport_nonempty μ) z
  obtain ⟨x,hx,rfl⟩ := hw
  have hdx : dist z (x:ℂ)≤δ := by rw [←hdw]; exact hz
  let B := Metric.ball x a
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBc : μ.real B < η := hballs x
  let p : K→ℝ := fun y=> ε/2 + Real.log 2 * B.indicator (fun _ : K => (1:ℝ)) y
  have hpI : Integrable p μ := (integrable_const _).add
    (((integrable_const (1:ℝ)).indicator hB).const_mul (Real.log 2))
  have hpt : (∫ y,p y ∂μ)=ε/2+Real.log 2*μ.real B := by
    dsimp [p]
    rw [integral_add (integrable_const _) (((integrable_const (1:ℝ)).indicator hB).const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul,integral_indicator hB]
    simp
  have hpBound : (∫ y,p y ∂μ)≤ε := by
    rw [hpt]
    have H := (lt_div_iff₀ (by positivity : 0<2*(Real.log 2+1))).1
      (show μ.real B<ε/(2*(Real.log 2+1)) from hBc)
    have hn : 0≤μ.real B := measureReal_nonneg
    nlinarith
  have hpoint : ∀ᵐ y ∂μ,
      ambientTruncKernel R (x:ℂ) y-p y≤ambientTruncKernel R z y := by
    filter_upwards [Measure.support_mem_ae (μ:=μ)] with y hy
    have hnear : dist z (x:ℂ)≤dist z (y:ℂ) := by
      rw [←hdw]
      exact Metric.infDist_le_dist_of_mem (x:=z) (show (y:ℂ)∈ambientMeasureSupport μ from ⟨y,hy,rfl⟩)
    have htri : dist (x:ℂ) (y:ℂ)≤dist z (x:ℂ)+dist z (y:ℂ) := by
      rw [dist_comm z (x:ℂ)]
      exact dist_triangle _ _ _
    have epos : 0<Real.exp (-(R:ℝ)) := Real.exp_pos _
    change Real.log (max (dist (x:ℂ) (y:ℂ)) (Real.exp (-(R:ℝ))))-p y≤
      Real.log (max (dist z (y:ℂ)) (Real.exp (-(R:ℝ))))
    by_cases hyB : y∈B
    · have hm : (1/2:ℝ)*dist (x:ℂ) (y:ℂ)≤dist z (y:ℂ) := by linarith
      have H := log_max_mul_lower epos (by norm_num : (0:ℝ)<1/2)
        (by norm_num : (1/2:ℝ)≤1) hm
      rw [Real.log_div one_ne_zero (by norm_num : (2:ℝ)≠0),Real.log_one,zero_sub] at H
      dsimp [p]
      rw [Set.indicator_of_mem hyB,mul_one]
      linarith
    · have hfar : a≤dist (x:ℂ) (y:ℂ) := by
        have H : a≤dist y x := le_of_not_gt (fun h=>hyB (Metric.mem_ball.mpr h))
        rw [dist_comm] at H
        exact H
      have hmul := mul_le_mul_of_nonneg_right hfar (sub_nonneg.mpr hq1.le)
      have hd : dist z (x:ℂ)≤(1-q)*dist (x:ℂ) (y:ℂ) := by
        dsimp [δ] at hdx
        linarith
      have hm : q*dist (x:ℂ) (y:ℂ)≤dist z (y:ℂ) := by nlinarith
      have H := log_max_mul_lower epos hq hq1.le hm
      rw [hqlog] at H
      dsimp [p]
      rw [Set.indicator_of_notMem hyB,mul_zero,add_zero]
      linarith
  have hxI:=integrable_ambientTruncKernel_row hK μ R (x:ℂ)
  have hzI:=integrable_ambientTruncKernel_row hK μ R z
  have hInt:=integral_mono_ae (hxI.sub hpI) hzI hpoint
  change (∫ y : K, ambientTruncKernel R (x:ℂ) y - p y ∂μ) ≤
    (∫ y : K, ambientTruncKernel R z y ∂μ) at hInt
  rw [integral_sub hxI hpI] at hInt
  change ambientTruncPotential μ R (x:ℂ)-(∫ y,p y ∂μ)≤ambientTruncPotential μ R z at hInt
  have hsupport:=equilibrium_support_trunc_lower hK μ I hEq R x hx
  linarith

/-- The lower Frostman inequality on the unit disk. All inputs are actual
probability measure and logarithmic potential data; no regularity of the
support beyond compactness and no equilibrium theorem is assumed. -/
theorem equilibrium_potential_global_lower (hK : IsCompact K) (hne : K.Nonempty)
    (hKd : ∀ x:K, ‖(x:ℂ)‖≤1) (μ:Measure K) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (I:ℝ) (hI:I≤Real.log 2)
    (hEq:∀ᵐ x ∂μ, extendedLogPotential μ x=(I:EReal)) :
    ∀ z:ℂ, ‖z‖≤1 → (I:EReal)≤ambientExtendedPotential μ z := by
  let S := ambientMeasureSupport μ
  have hA : ∀ᵐ y ∂μ, y∈μ.support := Measure.support_mem_ae
  have houter (z:ℂ) (hz:3≤‖z‖) (R:ℕ) : I≤ambientTruncPotential μ R z := by
    have hpoint (y:K) : Real.log 2≤ambientTruncKernel R z y := by
      have hd : (2:ℝ)≤dist z (y:ℂ) := by
        have h := dist_triangle z (y:ℂ) (0:ℂ)
        simp only [dist_zero_right] at h
        linarith [hKd y]
      unfold ambientTruncKernel
      exact Real.log_le_log (by norm_num) (hd.trans (le_max_left _ _))
    have h := integral_mono (integrable_const (Real.log 2))
      (integrable_ambientTruncKernel_row hK μ R z) hpoint
    rw [integral_const,probReal_univ,one_smul] at h
    exact hI.trans h
  intro z hz
  have happ (ε:ℝ) (hε:0<ε) : ((I-ε:ℝ):EReal)≤ambientExtendedPotential μ z := by
    obtain ⟨δ,hδ,hcollar⟩ := equilibrium_near_support_trunc_lower hK μ I hEq ε hε
    by_cases hnear : Metric.infDist z S≤δ
    · unfold ambientExtendedPotential
      apply le_iInf
      intro R
      exact EReal.coe_le_coe_iff.mpr (hcollar z hnear R)
    have hfar : δ<Metric.infDist z S := lt_of_not_ge hnear
    obtain ⟨R,hR⟩:=exists_nat_gt (-Real.log δ)
    have hRδ : Real.exp (-(R:ℝ))≤δ := by
      calc
        _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := Real.exp_log hδ
    let Ω : Set ℂ := {w | δ<Metric.infDist w S} ∩ {w | ‖w‖<3}
    have hΩ : IsOpen Ω :=
      (isOpen_lt continuous_const (Metric.continuous_infDist_pt (s:=S))).inter
        (isOpen_lt continuous_norm continuous_const)
    have hΩb : Bornology.IsBounded Ω := by
      have hball : Bornology.IsBounded (Metric.ball (0:ℂ) 3) := Metric.isBounded_ball
      apply hball.subset
      intro w hw
      have hnorm : ‖w‖<3 := hw.2
      simpa only [Metric.mem_ball,dist_zero_right] using hnorm
    have hclose : closure Ω ⊆ {w:ℂ | δ≤Metric.infDist w S ∧ ‖w‖≤3} := by
      apply closure_minimal
      · intro w hw
        exact ⟨hw.1.le,hw.2.le⟩
      · exact (isClosed_le continuous_const (Metric.continuous_infDist_pt (s:=S))).inter
          (isClosed_le continuous_norm continuous_const)
    have hsep (w:ℂ) (hw:w∈closure Ω) (y:K) (hy:y∈μ.support) :
        Real.exp (-(R:ℝ))≤dist w (y:ℂ) :=
      hRδ.trans ((hclose hw).1.trans (Metric.infDist_le_dist_of_mem (x:=w)
        (show (y:ℂ)∈S from ⟨y,hy,rfl⟩)))
    have hzΩ : z∈Ω := ⟨hfar,hz.trans_lt (by norm_num)⟩
    obtain ⟨v,hv,hvle⟩ := ambientTruncPotential_min_frontier hK μ μ.support hA R Ω hΩ hΩb hsep hzΩ
    have hfront : I-ε≤ambientTruncPotential μ R v := by
      by_cases hvnear : Metric.infDist v S≤δ
      · exact hcollar v hvnear R
      · have hvnot : v∉Ω := by
          rw [hΩ.frontier_eq] at hv
          exact hv.2
        have hnorm : 3≤‖v‖ := le_of_not_gt (fun hh=>hvnot ⟨lt_of_not_ge hvnear,hh⟩)
        exact (sub_le_self I hε.le).trans (houter v hnorm R)
    have hzsep : ∀ᵐ y : K ∂μ, Real.exp (-(R:ℝ))≤dist z (y:ℂ) :=
      hA.mono (fun y hy=>hsep z (subset_closure hzΩ) y hy)
    rw [ambientExtendedPotential_eq_trunc_of_separated hK μ R z hzsep]
    exact EReal.coe_le_coe_iff.mpr (hfront.trans hvle)
  unfold ambientExtendedPotential
  apply le_iInf
  intro R
  apply EReal.coe_le_coe_iff.mpr
  by_contra! hr
  let ε := (I-ambientTruncPotential μ R z)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  have H := (happ ε hε).trans (show ambientExtendedPotential μ z≤
    (ambientTruncPotential μ R z:EReal) from iInf_le _ R)
  have H' := EReal.coe_le_coe_iff.mp H
  dsimp [ε] at H'
  linarith

#print axioms equilibrium_potential_global_lower
end GHRAOne
