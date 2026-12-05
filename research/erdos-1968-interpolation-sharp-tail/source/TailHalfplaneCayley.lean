module
public import TailHalfplaneRational

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open MeasureTheory Set Filter Complex Real Metric
open scoped ENNReal Topology BigOperators ComplexConjugate

/-- A real-valued continuous extension of the LOWER argument on every
nonzero point. On the open lower half-plane it is the principal argument;
at the negative real boundary it takes -pi rather than +pi. -/
def lowerArgument (z:ℂ) : ℝ := -Real.arccos (z.re/‖z‖)

theorem lowerArgument_measurable : Measurable lowerArgument := by
  unfold lowerArgument
  exact (Real.continuous_arccos.measurable.comp (Complex.continuous_re.measurable.div continuous_norm.measurable)).neg

theorem lowerArgument_continuousAt {z:ℂ} (hz:z≠0) : ContinuousAt lowerArgument z := by
  unfold lowerArgument
  exact (Real.continuous_arccos.continuousAt.comp
    (Complex.continuous_re.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hz))).neg

theorem lowerArgument_eq_arg {z:ℂ} (hz:z.im<0) : lowerArgument z=z.arg := by
  rw [Complex.arg_of_im_neg hz]
  rfl

theorem lowerArgument_bounds (z:ℂ) : -Real.pi≤lowerArgument z ∧ lowerArgument z≤0 := by
  unfold lowerArgument
  constructor <;> linarith [Real.arccos_nonneg (z.re/‖z‖),Real.arccos_le_pi (z.re/‖z‖)]

theorem lowerArgument_real {t:ℝ} (ht:t≠0) :
    lowerArgument (t:ℂ)=if t<0 then -Real.pi else 0 := by
  unfold lowerArgument
  rw [Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
  by_cases hn:t<0
  · rw [if_pos hn,abs_of_neg hn,show t/(-t)= -1 by field_simp [ht],Real.arccos_neg_one]
  · have hp : 0<t := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm ht)
    rw [if_neg hn,abs_of_pos hp,div_self ht,Real.arccos_one,neg_zero]

/-- Harmonic interval probability as a bounded real function. Its genuine
lower-half-plane formula and real boundary values follow below. -/
def hpWindow (l u:ℝ) (z:ℂ) : ℝ :=
  (lowerArgument (z-(l:ℂ))-lowerArgument (z-(u:ℂ)))/Real.pi

theorem hpWindow_measurable (l u:ℝ) : Measurable (hpWindow l u) := by
  unfold hpWindow
  exact ((lowerArgument_measurable.comp (continuous_id.sub continuous_const).measurable).sub
    (lowerArgument_measurable.comp (continuous_id.sub continuous_const).measurable)).div_const _

theorem hpWindow_abs_le (l u:ℝ) (z:ℂ) : |hpWindow l u z|≤1 := by
  unfold hpWindow
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ Real.pi_pos).mpr
    linarith [(lowerArgument_bounds (z-(l:ℂ))).1,(lowerArgument_bounds (z-(u:ℂ))).2]
  · apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [(lowerArgument_bounds (z-(l:ℂ))).2,(lowerArgument_bounds (z-(u:ℂ))).1]

theorem hpWindow_continuousAt {l u:ℝ}{z:ℂ} (hl:z≠(l:ℂ))(hu:z≠(u:ℂ)) :
    ContinuousAt (hpWindow l u) z := by
  have hL : ContinuousAt (fun v:ℂ=>lowerArgument (v-(l:ℂ))) z := by
    exact ContinuousAt.comp (f:=fun v:ℂ=>v-(l:ℂ)) (x:=z)
      (lowerArgument_continuousAt (sub_ne_zero.mpr hl))
      (continuous_id.sub continuous_const).continuousAt
  have hU : ContinuousAt (fun v:ℂ=>lowerArgument (v-(u:ℂ))) z := by
    exact ContinuousAt.comp (f:=fun v:ℂ=>v-(u:ℂ)) (x:=z)
      (lowerArgument_continuousAt (sub_ne_zero.mpr hu))
      (continuous_id.sub continuous_const).continuousAt
  exact (hL.sub hU).div_const _

theorem hpWindow_real {l u t:ℝ}(hlu:l≤u)(hl:t≠l)(hu:t≠u) :
    hpWindow l u (t:ℂ)=(if l≤t ∧ t≤u then 1 else 0) := by
  unfold hpWindow
  rw [←Complex.ofReal_sub,←Complex.ofReal_sub,lowerArgument_real (sub_ne_zero.mpr hl),
    lowerArgument_real (sub_ne_zero.mpr hu)]
  by_cases H:t<l
  · have H' : t<u := H.trans_le hlu
    simp [sub_neg.mpr H,sub_neg.mpr H',not_le_of_gt H]
  · by_cases J:u<t
    · have H' : ¬t<u := not_lt_of_ge J.le
      simp [sub_neg, H,H',not_le_of_gt J]
    · have htl : l≤t := le_of_not_gt H
      have htu : t<u := lt_of_le_of_ne (le_of_not_gt J) hu
      rw [if_neg (not_lt_of_ge (sub_nonneg.mpr htl)),if_pos (sub_neg.mpr htu),
        if_pos ⟨htl,htu.le⟩]
      simpa using (div_self Real.pi_ne_zero)

/-- Lower argument expressed via the exact standard arctangent. -/
theorem lowerArgument_arctan {z:ℂ} (hz:z.im<0) :
    lowerArgument z = Real.arctan (z.re/(-z.im))-Real.pi/2 := by
  let b := -z.im
  have hb : 0<b := neg_pos.mpr hz
  have hzn : z≠0 := by intro he; simp [he] at hz
  have hn : 0<‖z‖ := norm_pos_iff.mpr hzn
  have hs : Real.sqrt (1+(z.re/b)^2)=‖z‖/b := by
    have hsq : 1+(z.re/b)^2=‖z‖^2/b^2 := by
      rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      dsimp [b]
      field_simp [hz.ne] <;> ring
    rw [hsq,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _),abs_of_pos hb]
  have he : (z.re/b)/Real.sqrt (1+(z.re/b)^2)=z.re/‖z‖ := by
    rw [hs]
    field_simp [hb.ne',hn.ne']
  unfold lowerArgument
  rw [Real.arccos_eq_pi_div_two_sub_arcsin,Real.arctan_eq_arcsin,he]
  ring

/-- Exact interval density value at a strictly lower-half-plane point. -/
theorem hpWindow_poisson {l u:ℝ}{z:ℂ}(hlu:l≤u)(hz:z.im<0) :
    hpWindow l u z=(∫ t in Icc l u,poissonKernel (-z.im) (t-z.re) ∂volume) := by
  rw [poisson_interval_integral _ _ _ _ (neg_pos.mpr hz) hlu]
  unfold hpWindow
  rw [lowerArgument_arctan (by simpa [Complex.sub_im] using hz),
    lowerArgument_arctan (by simpa [Complex.sub_im] using hz)]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
  rw [show (z.re-l)/(-z.im) = -((l-z.re)/(-z.im)) by ring,
    show (z.re-u)/(-z.im) = -((u-z.re)/(-z.im)) by ring,Real.arctan_neg,Real.arctan_neg]
  ring

/-- Native Cayley map from the open unit disk, center x+ih. -/
def hpCayley (x h:ℝ)(z:ℂ) : ℂ := (x:ℂ)+(h:ℂ)*Complex.I*((1+z)/(1-z))

theorem hpCayley_measurable (x h:ℝ) : Measurable (hpCayley x h) := by
  unfold hpCayley; fun_prop

theorem hpCayley_analyticAt {x h:ℝ}{z:ℂ}(hz:z≠1) : AnalyticAt ℂ (hpCayley x h) z := by
  unfold hpCayley
  have hA : AnalyticAt ℂ (fun w:ℂ=>(1+w)/(1-w)) z :=
    (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id)
      (sub_ne_zero.mpr (Ne.symm hz))
  exact analyticAt_const.add (analyticAt_const.mul hA)

theorem hpCayley_zero (x h:ℝ) : hpCayley x h 0=(x:ℂ)+(h:ℂ)*Complex.I := by
  simp [hpCayley]

theorem hpCayley_im_pos {x h:ℝ}{z:ℂ}(hh:0<h)(hz:‖z‖<1) :
    0<(hpCayley x h z).im := by
  have hne : (1:ℂ)-z≠0 := by
    intro he
    have he' := (sub_eq_zero.mp he).symm
    rw [he',norm_one] at hz
    linarith
  have hq : 0<Complex.normSq (1-z) := Complex.normSq_pos.mpr hne
  have hnorm : z.re^2+z.im^2<1 := by
    have H : ‖z‖^2<1^2 := pow_lt_pow_left₀ hz (norm_nonneg _) (by norm_num)
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at H
    nlinarith
  have hr : 0<((1+z)/(1-z)).re := by
    rw [Complex.div_re]
    simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,zero_add,zero_sub]
    rw [←add_div]
    exact div_pos (by nlinarith [hnorm]) hq
  unfold hpCayley
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,mul_zero,mul_one,zero_mul,sub_zero,add_zero,zero_add]
  exact mul_pos hh hr

/-- Boundary value on the actual stereographic coordinates underlying
GHRA's independently verified uniform circle law. -/
theorem hpCayley_stereo (x h t:ℝ) :
    hpCayley x h (GHRAOne.entropyStereo t)=((x-h*t:ℝ):ℂ) := by
  have hd := GHRAOne.entropyStereo_denom_ne t
  have hp : 1+GHRAOne.entropyStereo t = (2*(t:ℂ))/((t:ℂ)-Complex.I) := by
    unfold GHRAOne.entropyStereo
    field_simp [hd] <;> ring
  have hm : 1-GHRAOne.entropyStereo t = (-2*Complex.I)/((t:ℂ)-Complex.I) := by
    unfold GHRAOne.entropyStereo
    field_simp [hd] <;> ring
  have he : (1+GHRAOne.entropyStereo t)/(1-GHRAOne.entropyStereo t) = (t:ℂ)*Complex.I := by
    rw [hp,hm]
    have hI : (-2:ℂ)*Complex.I≠0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp [hd,hI,Complex.I_ne_zero] <;> simp [Complex.I_sq,Complex.I_mul_I] <;> ring
  unfold hpCayley
  rw [he]
  push_cast
  calc
    _ = (x:ℂ)+(h:ℂ)*(t:ℂ)*(Complex.I*Complex.I) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

/-- The interior-radius mean identity, from the native disk MVT for the
imaginary part of analytic logarithms. The Cauchy angle map is the exact
previously verified one, not an unverified half-plane Poisson premise. -/
theorem hpWindow_cayley_mean {n:ℕ} (a w:Fin n→ℝ) (hw:∀i,0≤w i)(hsum:∑i,w i=1)
    (x h l u s:ℝ)(hh:0<h)(hs0:0≤s)(hs1:s<1) :
    (∫ t,hpWindow l u (cauchyTransform a w (hpCayley x h ((s:ℂ)*GHRAOne.entropyStereo t)))
      ∂GHRAOne.entropyRealMixture 0)=hpWindow l u (cauchyTransform a w ((x:ℂ)+(h:ℂ)*Complex.I)) := by
  let F : ℂ→ℂ := fun z=>cauchyTransform a w (hpCayley x h ((s:ℂ)*z))
  let G : ℂ→ℂ := fun z=>Complex.log (F z-(l:ℂ))-Complex.log (F z-(u:ℂ))
  have hnorm (z:ℂ)(hz:‖z‖≤1) : ‖(s:ℂ)*z‖<1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs0]
    exact (mul_le_of_le_one_right hs0 hz).trans_lt hs1
  have hupper (z:ℂ)(hz:‖z‖≤1) : 0<(hpCayley x h ((s:ℂ)*z)).im := hpCayley_im_pos hh (hnorm z hz)
  have him (z:ℂ)(hz:‖z‖≤1) : (F z).im<0 :=
    cauchyTransform_im_neg a w hw hsum (hupper z hz)
  have hF (z:ℂ)(hz:‖z‖≤1) : AnalyticAt ℂ F z := by
    have hne : (s:ℂ)*z≠1 := by
      intro he
      have H:=hnorm z hz
      rw [he,norm_one] at H
      linarith
    have hC : AnalyticAt ℂ (fun v:ℂ=>hpCayley x h ((s:ℂ)*v)) z :=
      (hpCayley_analyticAt hne).comp (analyticAt_const.mul analyticAt_id)
    have hno (i:Fin n) : hpCayley x h ((s:ℂ)*z)≠(a i:ℂ) := by
      intro he
      have H:=hupper z hz
      rw [he,Complex.ofReal_im] at H
      linarith
    exact AnalyticAt.comp (f:=fun v:ℂ=>hpCayley x h ((s:ℂ)*v)) (x:=z)
      (cauchyTransform_analyticAt a w hno) hC
  have hG (z:ℂ)(hz:‖z‖≤1) : AnalyticAt ℂ G z := by
    have hl : F z-(l:ℂ)∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]; exact (him z hz).ne))
    have hu : F z-(u:ℂ)∈Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]; exact (him z hz).ne))
    exact (((hF z hz).sub analyticAt_const).clog hl).sub (((hF z hz).sub analyticAt_const).clog hu)
  have hH : InnerProductSpace.HarmonicOnNhd (fun z=> (G z).im) (closedBall (0:ℂ) |(1:ℝ)|) := by
    intro z hz
    have hzn : ‖z‖≤1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    exact (hG z hzn).harmonicAt_im
  have hMean := InnerProductSpace.HarmonicOnNhd.circleAverage_eq (R:=1) hH
  have hvalue (z:ℂ)(hz:‖z‖≤1) : hpWindow l u (F z)=(1/Real.pi)*(G z).im := by
    unfold hpWindow G
    rw [lowerArgument_eq_arg (by simpa [Complex.sub_im] using him z hz),
      lowerArgument_eq_arg (by simpa [Complex.sub_im] using him z hz)]
    rw [Complex.sub_im,Complex.log_im,Complex.log_im]
    ring
  have hAV : Real.circleAverage (fun z=>hpWindow l u (F z)) 0 1=hpWindow l u (F 0) := by
    calc
      _ = Real.circleAverage (fun z=>(1/Real.pi)*(G z).im) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro v hv
        exact hvalue v (by simpa [Metric.mem_closedBall,dist_zero_right] using (Metric.sphere_subset_closedBall hv))
      _ = (1/Real.pi)*(G 0).im := by
        change Real.circleAverage ((1/Real.pi:ℝ) • (fun z=>(G z).im)) 0 1 = _
        rw [Real.circleAverage_smul,hMean,smul_eq_mul]
      _ = _ := (hvalue 0 (by simp)).symm
  have hFm : Measurable F := (cauchyTransform_measurable a w).comp
    ((hpCayley_measurable x h).comp (continuous_const.mul continuous_id).measurable)
  have hWm : Measurable (fun z=>hpWindow l u (F z)) := (hpWindow_measurable l u).comp hFm
  change (∫ t,hpWindow l u (F (GHRAOne.entropyStereo t)) ∂GHRAOne.entropyRealMixture 0)=_
  rw [←integral_map GHRAOne.entropyStereo_continuous.measurable.aemeasurable hWm.aestronglyMeasurable,
    GHRAOne.entropyCauchy_stereo_map,integral_map (continuous_circleMap 0 1).measurable.aemeasurable
      hWm.aestronglyMeasurable]
  rw [GHRAOne.angle_integral_circleAverage (fun z=>hpWindow l u (F z)),hAV]
  simp [F,hpCayley_zero]

end Erdos1968Tail
