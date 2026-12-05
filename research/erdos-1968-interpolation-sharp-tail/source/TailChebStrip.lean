module
public import TailChebCompare
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory Complex Metric
open scoped BigOperators Classical ENNReal Topology Polynomial

def thetaMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 (2*Real.pi))
def thetaMass (S:Set ℝ) : ℝ := thetaMeasure.real S

instance thetaMeasure_finite : IsFiniteMeasure thetaMeasure := by
  unfold thetaMeasure
  infer_instance

theorem thetaMass_nonneg (S:Set ℝ) : 0≤thetaMass S := ENNReal.toReal_nonneg

theorem thetaMass_mono {S T:Set ℝ} (h:S⊆T) : thetaMass S≤thetaMass T :=
  measureReal_mono h

theorem thetaMass_total : thetaMass univ=2*Real.pi := by
  unfold thetaMass thetaMeasure
  rw [measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le (by positivity),sub_zero]

theorem thetaMass_union_le (S T:Set ℝ) : thetaMass (S∪T)≤thetaMass S+thetaMass T :=
  measureReal_union_le S T

theorem thetaMass_of_measurable {S:Set ℝ} (hS:MeasurableSet S) :
    thetaMass S=volume.real (S∩Set.Ioc 0 (2*Real.pi)) := by
  unfold thetaMass thetaMeasure
  rw [measureReal_def,Measure.restrict_apply hS,measureReal_def]

private theorem tail_disk_mean {f:ℂ→ℂ} (hf:∀z:ℂ,‖z‖<1→DifferentiableAt ℂ f z)
    {r:ℝ} (hr:0<r) (hr1:r<1) :
    Real.circleAverage f 0 r=f 0 := by
  apply DiffContOnCl.circleAverage
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hz' : z∈closedBall (0:ℂ) |r|:=Metric.closure_ball_subset_closedBall hz
  have hnorm : ‖z‖≤r := by simpa [Metric.mem_closedBall,dist_zero_right,abs_of_pos hr] using hz'
  exact (hf z (hnorm.trans_lt hr1)).differentiableWithinAt

private theorem tail_circle_continuous {f:ℂ→ℂ} (hf:∀z:ℂ,‖z‖<1→ContinuousAt f z)
    {r:ℝ} (hr:0<r) (hr1:r<1) : Continuous (fun θ=>f (circleMap 0 r θ)) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  apply (hf _ ?_).comp (continuous_circleMap 0 r).continuousAt
  rwa [norm_circleMap_zero,abs_of_pos hr]

private theorem tail_re_div_nonneg {s:ℝ} (hs:0<s) {w:ℂ} (hw:0≤w.re) :
    0≤((s:ℂ)/((s:ℂ)+w)).re := by
  rw [Complex.div_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,zero_add,zero_mul,zero_div,add_zero]
  exact div_nonneg (mul_nonneg hs.le (add_nonneg hs.le hw)) (Complex.normSq_nonneg _)

private theorem tail_re_div_lower {s:ℝ} (hs:0<s) {w:ℂ} (hw:0≤w.re) (hn:‖w‖≤s) :
    (1/4:ℝ)≤((s:ℂ)/((s:ℂ)+w)).re := by
  have hden : (s:ℂ)+w≠0 := by
    intro he
    have hh:=congrArg Complex.re he
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at hh
    linarith
  have hdenpos : 0<Complex.normSq ((s:ℂ)+w) := Complex.normSq_pos.mpr hden
  rw [Complex.div_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,zero_add,zero_mul,zero_div,add_zero]
  apply (le_div_iff₀ hdenpos).2
  have ht : ‖(s:ℂ)+w‖≤2*s := by
    calc
      _≤‖(s:ℂ)‖+‖w‖ := norm_add_le _ _
      _≤_ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]; linarith
  rw [Complex.normSq_eq_norm_sq]
  have hs2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith [mul_nonneg hs.le hw]

/-- A right-half-plane analytic function of modulus one at zero has an endpoint
small-modulus estimate on every strictly interior circle. -/
theorem tail_small_modulus {w:ℂ→ℂ}
    (hDiff:∀z:ℂ,‖z‖<1→DifferentiableAt ℂ w z)
    (hRe:∀z:ℂ,‖z‖<1→0≤(w z).re) (hzero:‖w 0‖=1)
    {r s:ℝ} (hr:0<r) (hr1:r<1) (hs:0<s) (hs1:s≤1/2) :
    thetaMass {θ:ℝ | ‖w (circleMap 0 r θ)‖≤s}≤16*Real.pi*s := by
  let H : ℂ→ℂ := fun z=>(s:ℂ)/((s:ℂ)+w z)
  have hden (z:ℂ) (hz:‖z‖<1) : (s:ℂ)+w z≠0 := by
    intro he
    have he' := congrArg Complex.re he
    simp only [Complex.add_re,Complex.ofReal_re,Complex.zero_re] at he'
    linarith [hRe z hz]
  have hHDiff (z:ℂ) (hz:‖z‖<1) : DifferentiableAt ℂ H z :=
    (differentiableAt_const (s:ℂ)).div ((differentiableAt_const (s:ℂ)).add (hDiff z hz)) (hden z hz)
  have hmean := tail_disk_mean hHDiff hr hr1
  have hc := tail_circle_continuous (fun z hz=>(hHDiff z hz).continuousAt) hr hr1
  have hI : CircleIntegrable H 0 r := hc.intervalIntegrable _ _
  have hmeanR := congrArg Complex.re hmean
  rw [tail_circleAverage_re hI,Real.circleAverage_def,smul_eq_mul] at hmeanR
  let f : ℝ→ℝ := fun θ=>(H (circleMap 0 r θ)).re
  have hfc:Continuous f:=Complex.continuous_re.comp hc
  have hH0 : (H 0).re≤2*s := by
    have h0 : ‖(s:ℂ)+w 0‖≥1/2 := by
      have ht : ‖w 0‖≤‖(s:ℂ)+w 0‖+‖(s:ℂ)‖ := by
        calc
          _=‖((s:ℂ)+w 0)-(s:ℂ)‖ := by congr 1; ring
          _≤_:=norm_sub_le _ _
      rw [hzero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at ht
      linarith
    apply (Complex.re_le_norm _).trans
    unfold H
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact (div_le_iff₀ (lt_of_lt_of_le (by norm_num) h0)).2 (by nlinarith)
  have hIbound : (∫ θ,f θ ∂thetaMeasure)≤4*Real.pi*s := by
    have hpi:0<2*Real.pi:=by positivity
    change (2*Real.pi)⁻¹*(∫ θ in 0..2*Real.pi,f θ)=(H 0).re at hmeanR
    rw [intervalIntegral.integral_of_le hpi.le] at hmeanR
    change (2*Real.pi)⁻¹*(∫ θ,f θ ∂thetaMeasure)=(H 0).re at hmeanR
    have he := (eq_div_iff hpi.ne').1 (show (H 0).re=(∫ θ,f θ ∂thetaMeasure)/(2*Real.pi) by
      rw [←hmeanR]; ring)
    nlinarith [mul_le_mul_of_nonneg_right hH0 hpi.le]
  let S : Set ℝ := {θ:ℝ | ‖w (circleMap 0 r θ)‖≤s}
  have hwC:=tail_circle_continuous (fun z hz=>(hDiff z hz).continuousAt) hr hr1
  have hS:MeasurableSet S:=measurableSet_le hwC.norm.measurable measurable_const
  have hpt (θ:ℝ) : S.indicator (fun _=>(1/4:ℝ)) θ≤f θ := by
    have hz : ‖circleMap (0:ℂ) r θ‖<1 := by rwa [norm_circleMap_zero,abs_of_pos hr]
    by_cases hθ:θ∈S
    · rw [Set.indicator_of_mem hθ]
      exact tail_re_div_lower hs (hRe _ hz) hθ
    · rw [Set.indicator_of_notMem hθ]
      exact tail_re_div_nonneg hs (hRe _ hz)
  have hfi : Integrable f thetaMeasure := hfc.integrableOn_Ioc
  have hi := integral_mono ((integrable_const (1/4:ℝ)).indicator hS) hfi hpt
  rw [integral_indicator_const _ hS,smul_eq_mul] at hi
  change thetaMass S*(1/4:ℝ)≤∫ θ,f θ ∂thetaMeasure at hi
  change thetaMass S≤_
  linarith

private theorem tail_exp_re_arg (z:ℂ) :
    (((Real.pi/2:ℝ):ℂ)*I*z).re=-(Real.pi/2)*z.im := by
  simp [Complex.mul_re,Complex.mul_im]
private theorem tail_exp_im_arg (z:ℂ) :
    (((Real.pi/2:ℝ):ℂ)*I*z).im=(Real.pi/2)*z.re := by
  simp [Complex.mul_re,Complex.mul_im]

/-- True analytic-strip exponential tail, with exact coefficient π/2. -/
theorem strip_exp_tail {F:ℂ→ℂ}
    (hDiff:∀z:ℂ,‖z‖<1→DifferentiableAt ℂ F z)
    (hstrip:∀z:ℂ,‖z‖<1→|(F z).re|≤1) (hF0:(F 0).im=0)
    {r:ℝ} (hr:0<r) (hr1:r<1) (B:ℝ) :
    thetaMass {θ:ℝ | B< |(F (circleMap 0 r θ)).im| }≤32*Real.pi*Real.exp (-(Real.pi/2)*B) := by
  let w : ℂ→ℂ := fun z=>Complex.exp (((Real.pi/2:ℝ):ℂ)*I*F z)
  let s:=Real.exp (-(Real.pi/2)*B)
  have hs:0<s:=Real.exp_pos _
  have hwD (z:ℂ) (hz:‖z‖<1) : DifferentiableAt ℂ w z :=
    (((differentiableAt_const (((Real.pi/2:ℝ):ℂ)*I)).mul (hDiff z hz))).cexp
  have hwN (z:ℂ) : ‖w z‖=Real.exp (-(Real.pi/2)*(F z).im) := by
    rw [show w z=Complex.exp (((Real.pi/2:ℝ):ℂ)*I*F z) by rfl,Complex.norm_exp,tail_exp_re_arg]
  have hwR (z:ℂ) (hz:‖z‖<1) : 0≤(w z).re := by
    unfold w
    rw [Complex.exp_re,tail_exp_re_arg,tail_exp_im_arg]
    apply mul_nonneg (Real.exp_nonneg _)
    apply Real.cos_nonneg_of_mem_Icc
    have he:=abs_le.mp (hstrip z hz)
    constructor <;> nlinarith [Real.pi_pos]
  have hw0:‖w 0‖=1:=by rw [hwN,hF0,mul_zero,Real.exp_zero]
  by_cases hs1:s≤1/2
  · have hwInvD (z:ℂ) (hz:‖z‖<1) : DifferentiableAt ℂ (fun z=>(w z)⁻¹) z :=
      (hwD z hz).inv (Complex.exp_ne_zero _)
    have hwInvR (z:ℂ) (hz:‖z‖<1) : 0≤((w z)⁻¹).re := by
      rw [Complex.inv_re]; exact div_nonneg (hwR z hz) (Complex.normSq_nonneg _)
    have hwInv0:‖(w 0)⁻¹‖=1:=by rw [norm_inv,hw0,inv_one]
    have h1:=tail_small_modulus hwD hwR hw0 hr hr1 hs hs1
    have h2:=tail_small_modulus hwInvD hwInvR hwInv0 hr hr1 hs hs1
    have hsubset : {θ:ℝ | B< |(F (circleMap 0 r θ)).im| }⊆
        {θ:ℝ | ‖w (circleMap 0 r θ)‖≤s}∪{θ:ℝ | ‖(w (circleMap 0 r θ))⁻¹‖≤s} := by
      intro θ hθ
      change B < |(F (circleMap 0 r θ)).im| at hθ
      have hB:0≤B:=by
        by_contra hneg
        have :=Real.one_le_exp (by nlinarith [Real.pi_pos] : 0≤-(Real.pi/2)*B)
        linarith
      rcases lt_or_gt_of_ne (show (F (circleMap 0 r θ)).im≠0 from fun he=>by rw [he,abs_zero] at hθ; linarith) with h|h
      · right
        have ht : (F (circleMap 0 r θ)).im< -B := by rw [abs_of_neg h] at hθ; linarith
        change ‖(w (circleMap 0 r θ))⁻¹‖≤s
        rw [norm_inv,hwN,←Real.exp_neg]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.pi_pos]
      · left
        have ht:B<(F (circleMap 0 r θ)).im:=by rwa [abs_of_pos h] at hθ
        change ‖w (circleMap 0 r θ)‖≤s
        rw [hwN]
        apply Real.exp_le_exp.mpr
        nlinarith [Real.pi_pos]
    calc
      _≤thetaMass ({θ:ℝ | ‖w (circleMap 0 r θ)‖≤s}∪{θ:ℝ | ‖(w (circleMap 0 r θ))⁻¹‖≤s}) :=
        thetaMass_mono hsubset
      _≤_:= (thetaMass_union_le _ _).trans (by dsimp [s] at h1 h2; linarith)
  · calc
      _≤thetaMass univ:=thetaMass_mono (Set.subset_univ _)
      _≤_:=by rw [thetaMass_total]; dsimp [s] at hs1; nlinarith [Real.pi_pos]

theorem chebV_exp_tail {n:ℕ} (hn:7≤n) (q:Fin (n+n)→ℝ) (hq:∀i,|q i|≤1) (B:ℝ) :
    thetaMass {θ:ℝ | B< |chebV n q θ| }≤32*Real.pi*Real.exp (-(Real.pi/2)*B) := by
  have hh:=chebH_small hn
  exact strip_exp_tail (fun z hz=>chebHerglotz_diff (by omega) q hq hz)
    (fun z hz=>chebHerglotz_re_bound (by omega) q hq hz)
    (chebHerglotz_im_zero (by omega) q hq) (by linarith [hh.2] :0<1-chebH n)
    (by linarith [hh.1] :1-chebH n<1) B

end Erdos1968Tail
