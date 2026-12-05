module
public import TailWeightInterval

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter MeasureTheory Finset
open scoped Classical BigOperators ENNReal Topology

private theorem weighted_test {k b F:ℝ→ℝ}(hk:TailKernelFacts k)
    (hPSD:∀ f:ℝ→ℝ,Integrable f→0≤ innerConv k f f)
    (hb:Integrable b)(hbC:Continuous b)(hb0:∀x,0<b x)
    (hF:Continuous F)(hF0:∀x,0≤F x){l u:ℝ}(hlu:l<u)
    (hFr:∀x∈Icc l u,F x*conv k b x≤b x) :
    (∫ x in Icc l u, F x*conv k (intervalIndicator (Icc l u)) x)^2/(u-l)≤
      ∫ x in Icc l u,F x := by
  let S:=Icc l u
  let f:=S.indicator F
  let g:=intervalIndicator S
  have hS:MeasurableSet S:=measurableSet_Icc
  have hfi:Integrable f:=hF.integrableOn_Icc.integrable_indicator hS
  have hgi:Integrable g:=intervalIndicator_integrable_Icc l u
  have hf0:∀x,0≤f x:=fun x=>by
    by_cases hx:x∈S <;> simp [f,hx,hF0 x]
  have hsv : (fun x=>f x^2/b x)=S.indicator (fun x=>F x^2/b x) := by
    funext x
    by_cases hx:x∈S <;> simp [f,hx]
  have hvi:Integrable (fun x=>f x^2/b x) := by
    rw [hsv]
    exact ((hF.pow 2).div hbC (fun x=>(hb0 x).ne')).integrableOn_Icc.integrable_indicator hS
  have hw:=innerConv_weighted_le hk hb hfi hb0 hvi
  have hpoint (x:ℝ):conv k b x*(f x^2/b x)≤f x := by
    by_cases hx:x∈S
    · simp only [f,Set.indicator_of_mem hx]
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (hb0 x)).2
      have h := mul_le_mul_of_nonneg_right (hFr x hx) (hF0 x)
      nlinarith only [h]
    · simp [f,Set.indicator_of_notMem hx]
  have hi:=integral_mono (innerConv_integrable hk hb hvi) hfi hpoint
  have hupper : innerConv k f f≤∫ x in S,F x := by
    rw [show (∫ x in S,F x)=∫ x,f x from (integral_indicator hS).symm]
    exact hw.trans hi
  have hdiag : innerConv k g g≤u-l:=innerConv_intervalIndicator_upper hk hlu.le
  have hsch := innerConv_schwarz hk hPSD hfi hgi (sub_pos.mpr hlu) hdiag
  have hc : innerConv k f g=∫ x in S,F x*conv k g x := by
    rw [innerConv_symm hk hfi hgi]
    unfold innerConv
    rw [←integral_indicator hS]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by
      by_cases hx:x∈S <;> simp [f,hx,mul_comm]
  rw [hc] at hsch
  exact hsch.trans hupper

/-- Global weighted geometric-scale estimate, uniform over every finite row. -/
theorem scale_weight_integral_bound {n:ℕ}(R:Row n)(hn:0<n){Δ:ℝ}(hΔ:0<Δ)
    (hΔ1:Δ≤1){j:ℕ}(hj:0<j) :
    (∫ x in Icc (-1:ℝ) 1,scaleWeight R Δ j x)≤192/scaleL Δ j := by
  let k:=scaleKernel Δ j 0
  let b:=rowGamma R (scaleEta Δ j)
  let S:=Icc (-1:ℝ) 1
  let F:=fun x=>b x/conv k b x
  have hη:=scaleEta_pos Δ j
  have hk:TailKernelFacts k:=scaleK_facts hΔ hj hη
  have hPSD:∀ f:ℝ→ℝ, Integrable f→0≤ innerConv k f f:=scaleK_PSD hΔ hj hη
  have hb:Integrable b:=rowGamma_integrable R hη
  have hbC:Continuous b:=continuous_rowGamma R hη
  have hb0:∀ x,0<b x:=rowGamma_pos R hn hη
  have hk0:∀x,0<conv k b x:=scaleK_conv_gamma_pos R hn hΔ hj hη hη
  have hkC:Continuous (conv k b):=continuous_scaleK_conv_gamma R hΔ hj hη hη
  have hF:Continuous F:=hbC.div hkC (fun x=>(hk0 x).ne')
  have hF0:∀x,0≤F x:=fun x=>div_nonneg (hb0 x).le (hk0 x).le
  have hFr (x:ℝ)(hx:x∈S):F x*conv k b x≤b x:=by
    dsimp [F]
    rw [div_mul_cancel₀ _ (hk0 x).ne']
  let M:=∫ x in S,F x
  let C:=∫ x in S,F x*conv k (intervalIndicator S) x
  have hM0:0≤M:=integral_nonneg (fun x=>hF0 x)
  have hC : M/4≤C := by
    have hCint : IntegrableOn (fun x=>F x*conv k (intervalIndicator S) x) S := by
      have hFI : Integrable (S.indicator F):=hF.integrableOn_Icc.integrable_indicator measurableSet_Icc
      have hi:=innerConv_integrable hk (intervalIndicator_integrable_Icc (-1) 1) hFI
      apply Integrable.congr hi.integrableOn
      filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Icc)] with x hx
      simp [S,Set.indicator_of_mem hx,mul_comm]
    have hi := integral_mono_ae ((hF.integrableOn_Icc).div_const 4) hCint (by
      filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Icc)] with x hx
      have h:=mul_le_mul_of_nonneg_left (scaleK_large_interval_lower hΔ hj hx) (hF0 x)
      linarith)
    rw [integral_div] at hi
    exact hi
  have hq := weighted_test hk hPSD hb hbC hb0 hF hF0 (by norm_num : (-1:ℝ)<1) hFr
  change C^2/(1-(-1))≤M at hq
  have hC0:0≤C:= (div_nonneg hM0 (by norm_num)).trans hC
  have hs:=pow_le_pow_left₀ (div_nonneg hM0 (by norm_num : (0:ℝ)≤4)) hC 2
  have hM : M≤32 := by
    by_contra! he
    have hpos:=mul_pos (sub_pos.mpr he) (show 0<M by linarith)
    nlinarith only [hs,hq,hpos]
  have hL:=scaleL_pos hΔ hj
  have hsR:0<scaleR Δ:=Real.exp_pos _
  have hsR3:scaleR Δ≤3:=(Real.exp_le_exp.mpr hΔ1).trans Real.exp_one_lt_three.le
  have hpoint (x:ℝ) : scaleWeight R Δ j x≤(2*scaleR Δ/scaleL Δ j)*F x := by
    have h := scaleK_gamma_offset_zero_le R hΔ hj x
    have hJ:=scaleJ_pos R hn hΔ hj x
    dsimp [scaleWeight,F,b,k]
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hJ (hk0 x)).2
    have hh:=mul_le_mul_of_nonneg_left h (hb0 x).le
    dsimp [k,b] at hh
    nlinarith only [hh]
  have hWi : IntegrableOn (scaleWeight R Δ j) S volume :=
    (continuous_scaleWeight R hn hΔ hj).integrableOn_Icc
  have hFi : IntegrableOn F S volume:=hF.integrableOn_Icc
  have hW := integral_mono_ae hWi (hFi.const_mul (2*scaleR Δ/scaleL Δ j))
    (Eventually.of_forall hpoint)
  rw [integral_const_mul] at hW
  change _≤(2*scaleR Δ/scaleL Δ j)*M at hW
  apply hW.trans
  have h := mul_le_mul_of_nonneg_left hM (div_nonneg (by positivity) hL.le :
      0≤2*scaleR Δ/scaleL Δ j)
  apply h.trans
  calc
    _ = 64*scaleR Δ/scaleL Δ j := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hL.le

/-- The truncated reciprocal estimate for the central unit interval. The
constant is deliberately rounded upward; no asymptotic hypothesis enters. -/
theorem scaleK_reciprocal_bound {n:ℕ}(R:Row n)(hn:0<n){Δ:ℝ}(hΔ:0<Δ)(hΔ1:Δ≤1)
    {j:ℕ}(hj:0<j){h:ℝ}(hh:0<h)(hhη:h<scaleEta Δ j/2) :
    (∫ x in centralInterval,min 2 (1/(conv (scaleKernel Δ j h) (rowGamma R h) x/rowGamma R h x)))≤
      1+4*16/scaleL Δ j := by
  have hη : h<scaleEta Δ j:=by linarith [scaleEta_pos Δ j]
  let k:=scaleKernel Δ j h
  let b:=rowGamma R h
  let S:=centralInterval
  let F:=fun x=>min 2 (b x/conv k b x)
  let g:=intervalIndicator S
  have hk:TailKernelFacts k:=scaleK_facts hΔ hj hη
  have hPSD:∀ f:ℝ→ℝ,Integrable f→0≤ innerConv k f f:=scaleK_PSD hΔ hj hη
  have hb:Integrable b:=rowGamma_integrable R hh
  have hbC:Continuous b:=continuous_rowGamma R hh
  have hb0:∀x,0<b x:=rowGamma_pos R hn hh
  have hk0:∀x,0<conv k b x:=scaleK_conv_gamma_pos R hn hΔ hj hη hh
  have hkC:Continuous (conv k b):=continuous_scaleK_conv_gamma R hΔ hj hη hh
  have hF:Continuous F:=continuous_const.min (hbC.div hkC (fun x=>(hk0 x).ne'))
  have hF0:∀x,0≤F x:=fun x=>le_min (by norm_num) (div_nonneg (hb0 x).le (hk0 x).le)
  have hF2:∀x,F x≤2:=fun x=>min_le_left _ _
  have hFr (x:ℝ)(hx:x∈S):F x*conv k b x≤b x:=by
    dsimp [F]
    have h' := mul_le_mul_of_nonneg_right (min_le_right (2:ℝ) (b x/conv k b x)) (hk0 x).le
    rwa [div_mul_cancel₀ _ (hk0 x).ne'] at h'
  let M:=∫ x in S,F x
  let C:=∫ x in S,F x*conv k g x
  let e:=16/scaleL Δ j
  have he:0≤e:=div_nonneg (by norm_num) (scaleL_pos hΔ hj).le
  have hM0:0≤M:=integral_nonneg (fun x=>hF0 x)
  have hCint : IntegrableOn (fun x=>F x*conv k g x) S := by
    apply (conv_integrable hk (intervalIndicator_integrable_Icc _ _)).integrableOn.bdd_mul (c:=2)
      hF.aestronglyMeasurable
    exact Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (hF0 x)]; exact hF2 x
  have hGint:IntegrableOn (conv k g) S:=(conv_integrable hk (intervalIndicator_integrable_Icc _ _)).integrableOn
  have hGI:IntegrableOn (fun x:ℝ=>1-conv k g x) S:=(continuous_const.integrableOn_Icc).sub hGint
  have hGle:∀x,conv k g x≤1:=conv_one_bound hk (intervalIndicator_integrable_Icc _ _)
    (intervalIndicator_nonneg _) (intervalIndicator_le_one _)
  have hE : (∫ x in S,1-conv k g x)≤e := by
    have h1int : IntegrableOn (fun _ : ℝ=>(1:ℝ)) S volume :=
      continuous_const.integrableOn_Icc
    rw [integral_sub h1int hGint,integral_const]
    have hlen : (volume.restrict S).real univ=1 := by
      rw [measureReal_def,Measure.restrict_apply_univ]
      dsimp [S,centralInterval]
      rw [Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [hlen,smul_eq_mul,one_mul]
    have hc : innerConv k g g=∫ x in S,conv k g x := by
      unfold innerConv
      rw [←integral_indicator (show MeasurableSet S from measurableSet_Icc)]
      apply integral_congr_ae
      exact Eventually.of_forall fun x=>by
        by_cases hx:x∈S <;> simp [g,intervalIndicator,hx]
    rw [←hc]
    exact (scaleK_central_loss hΔ hj hh.le hη).trans (by
      dsimp [e]; apply div_le_div_of_nonneg_right (by norm_num) (scaleL_pos hΔ hj).le)
  have hCX : M-2*e≤C := by
    have hp : ∀ x,F x-F x*conv k g x≤2*(1-conv k g x):=fun x=>by
      have h':=mul_le_mul_of_nonneg_right (hF2 x) (sub_nonneg.mpr (hGle x))
      linarith only [h']
    have hFi : IntegrableOn F S volume:=hF.integrableOn_Icc
    have hi:=integral_mono_ae (hFi.sub hCint) (hGI.const_mul 2) (Eventually.of_forall hp)
    change (∫ x in S,F x-F x*conv k g x) ≤ ∫ x in S,2*(1-conv k g x) at hi
    rw [integral_sub hFi hCint,integral_const_mul] at hi
    change M-C≤2*(∫ x in S,1-conv k g x) at hi
    linarith
  have hq:=weighted_test hk hPSD hb hbC hb0 hF hF0 (by norm_num : -(1/2:ℝ)<1/2) hFr
  change C^2/(1/2- -(1/2:ℝ))≤M at hq
  norm_num at hq
  have hM : M≤1+4*e := by
    by_contra! hfail
    have hS0 : 0≤M-2*e:=by linarith
    have hs:=pow_le_pow_left₀ hS0 hCX 2
    have h1:=mul_pos (show 0<M-1-4*e by linarith) (show 0<M-2*e by linarith)
    have h2:=mul_nonneg (show 0≤2*e by linarith) (show 0≤M-2*e-1 by linarith)
    nlinarith only [hs,hq,h1,h2]
  have hF' (x:ℝ) : min 2 (1/(conv k b x/b x))=F x := by
    dsimp [F]
    rw [one_div,inv_div]
  change (∫ x in S,min 2 (1/(conv k b x/b x)))≤_
  simp_rw [hF']
  change M≤_
  dsimp [e] at hM
  convert hM using 1 <;> ring

end Erdos1968Tail
