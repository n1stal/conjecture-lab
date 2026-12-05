module
public import TailLayerCakeNear
public import TailScaleSum
public import TailRamp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset MeasureTheory
open scoped Classical ENNReal Topology BigOperators

private theorem scaleEventIntegral_nonneg' {n:ℕ}(R:Row n){t β h Δ:ℝ}(hh:0<h)(j:ℕ)
    (w:ℝ→ℝ)(hwn:∀x,0≤w x) : 0≤scaleEventIntegral R t β h Δ j w := by
  unfold scaleEventIntegral
  apply integral_nonneg
  intro p
  have hp:0≤pairPoisson h p:=poissonKernel_nonneg hh.le _
  have H:(0:ℝ)≤(scalePairEvent R t β h Δ j).indicator (fun _=>1) p := by
    by_cases hp':p∈scalePairEvent R t β h Δ j <;> simp [hp']
  exact mul_nonneg (mul_nonneg hp (hwn p.1)) H

/-- Uniform absolute constant in the discrete weighted layer-cake upper
bound. The tau error can grow linearly in the terminal height, because
its selection precedes the small-height and all-row threshold choices. -/
theorem scaleSlack_uniform_upper :
    ∃ C:ℝ,0<C ∧ ∀ {n:ℕ}(R:Row n)(hn:0<n){A β h Δ Q τ:ℝ}
      (hA:0<A)(hβ:0<β)(hh:0<h)(hΔ:0<Δ)(hΔ1:Δ≤1)(hQ:0≤Q)(hτ:0≤τ)
      (J:ℕ)(hJL:2≤scaleL Δ J)
      (hsmall:Q*h≤1/2)(hη:Q*h≤scaleEta Δ J)
      (hβnear:(1+Q*h/scaleEta Δ J)^2≤β)
      (htail:∀ x:ℝ,(∫ y in {y:ℝ|Q*h< |x-y|},poissonKernel h (x-y))≤τ),
      scaleSlack R (Real.pi*A/2) β h Δ J ≤
        C*(rowTail R A*Real.exp (scaleL Δ J)/scaleL Δ J+τ*(1+scaleL Δ J)) := by
  obtain ⟨Cu,hCu,hu⟩:=row_unweighted_bad_bound
  obtain ⟨Cw,hCw,hw⟩:=row_weighted_bad_bound
  let C:=max (2*Cu+192*Cw) 386
  refine ⟨C,lt_of_lt_of_le (by norm_num) (le_max_right _ _),?_⟩
  intro n R hn A β h Δ Q τ hA hβ hh hΔ hΔ1 hQ hτ J hJL hsmall hη hβnear htail
  let t:=Real.pi*A/2
  let e:=rowTail R A
  let L:=scaleL Δ J
  have ht:0<t:=by dsimp [t]; positivity
  have he:0≤e:=rowTail_nonneg hn R A
  have hL:0<L:=by linarith
  obtain ⟨j,hj0,hjJ,hjL,hj2⟩:=scale_cut_index hΔ hΔ1 hJL
  have hE0 : scaleEventIntegral R t β h Δ j (fun _=>1)≤Cu*e+τ := by
    have h := scaleEvent_integral_localized R hn ht hβ hh hΔ hQ hτ
      (show 0≤(1:ℝ) by norm_num) hj0 hjJ hsmall hβnear htail
      (fun _=>1) continuous_const (fun _=>zero_le_one) (fun _ _ _=>by norm_num)
    simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul,centralInterval_real_volume] at h
    have hb := hu R hn hA hΔ hΔ1 j hj0 hj2
    change volume.real (scaleBad R t Δ j)≤Cu*e at hb
    linarith only [h,hb]
  have hE (k:ℕ)(hk:k∈Finset.Ico j J) :
      scaleEventIntegral R t β h Δ (k+1) (scaleWeight R Δ (k+1)) ≤
        (16*Cw*e)*(Real.exp (scaleL Δ (k+1))/scaleL Δ (k+1))+
          (192*τ)*(1/scaleL Δ (k+1)) := by
    have hkL:k+1≤J := by have :=(Finset.mem_Ico.mp hk).2; omega
    have hk0:0<k+1:=by omega
    have hwc:=continuous_scaleWeight R hn hΔ hk0
    have hwn:=scaleWeight_nonneg R hn hΔ (k+1)
    have hηk : Q*h≤scaleEta Δ (k+1) := hη.trans (scaleEta_antitone hΔ.le hkL)
    have h:=scaleEvent_integral_localized R hn ht hβ hh hΔ hQ hτ
      (show 0≤(16:ℝ) by norm_num) hk0 hkL hsmall hβnear htail
      (scaleWeight R Δ (k+1)) hwc hwn
      (fun x y hxy=>scaleWeight_near_le R hn hΔ hk0 (hxy.trans hηk))
    have hcentral : (∫ x in centralInterval,scaleWeight R Δ (k+1) x)≤192/scaleL Δ (k+1) := by
      have hfull := scale_weight_integral_bound R hn hΔ hΔ1 hk0
      apply le_trans _ hfull
      exact integral_mono_measure (Measure.restrict_mono centralInterval_subset_unit le_rfl)
        (Eventually.of_forall hwn) (hwc.continuousOn.integrableOn_compact isCompact_Icc)
    have hbad := hw R hn hA hΔ hΔ1 (k+1) hk0
    calc
      _ ≤ 16*(∫ x in scaleBad R t Δ (k+1),scaleWeight R Δ (k+1) x)+
          τ*(∫ x in centralInterval,scaleWeight R Δ (k+1) x) := h
      _ ≤ 16*(Cw*e*Real.exp (scaleL Δ (k+1))/scaleL Δ (k+1))+
          τ*(192/scaleL Δ (k+1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hbad (by norm_num))
          (mul_le_mul_of_nonneg_left hcentral hτ)
      _ = _ := by ring
  let S:=∑ k∈Finset.Ico j J,scaleEventIntegral R t β h Δ (k+1) (scaleWeight R Δ (k+1))
  have hS0:0≤S:=Finset.sum_nonneg fun k _=>
    scaleEventIntegral_nonneg' (t:=t) (β:=β) (Δ:=Δ) R hh (k+1) _ (scaleWeight_nonneg R hn hΔ (k+1))
  have hS : Δ*S ≤ (16*Cw*e)*(6*Real.exp L/L)+(192*τ)*L := by
    calc
      _ ≤ Δ*∑ k∈Finset.Ico j J,
        ((16*Cw*e)*(Real.exp (scaleL Δ (k+1))/scaleL Δ (k+1))+
          (192*τ)*(1/scaleL Δ (k+1))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hE) hΔ.le
      _ = (16*Cw*e)*(Δ*∑ k∈Finset.Ico j J,Real.exp (scaleL Δ (k+1))/scaleL Δ (k+1))+
          (192*τ)*(Δ*∑ k∈Finset.Ico j J,1/scaleL Δ (k+1)) := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (scale_exp_sum_bound hΔ hΔ1 hjJ hjL) (by positivity))
        (mul_le_mul_of_nonneg_left (scale_recip_sum_bound hΔ hjJ hjL) (by positivity))
  have hratio : Δ/scaleR Δ≤Δ := by
    apply (div_le_iff₀ (Real.exp_pos _)).2
    simpa only [one_mul,mul_one,mul_comm (scaleR Δ) Δ] using
      mul_le_mul_of_nonneg_left (Real.one_le_exp hΔ.le) hΔ.le
  have hslack := scaleSlack_le_finite_events R hn ht hβ hh hΔ hjJ
  have hS' : 2*(Δ/scaleR Δ)*S≤2*((16*Cw*e)*(6*Real.exp L/L)+(192*τ)*L) := by
    calc
      _ ≤ (2*Δ)*S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by norm_num)) hS0
      _ = 2*(Δ*S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hS (by norm_num)
  let X:=e*Real.exp L/L
  let Y:=τ*(1+L)
  have hX:0≤X:=by dsimp [X]; positivity
  have hY:0≤Y:=by dsimp [Y]; positivity
  have heX:e≤X:=by
    have h1 : 1≤Real.exp L/L := (le_div_iff₀ hL).2 (by linarith [Real.add_one_le_exp L])
    calc
      e = e*1 := by ring
      _ ≤ e*(Real.exp L/L) := mul_le_mul_of_nonneg_left h1 he
      _ = X := by dsimp [X]; ring
  have herror : 2*τ+384*τ*L≤386*Y:=by
    dsimp only [Y]
    nlinarith only [hτ,mul_nonneg hτ hL.le]
  have hfirst : scaleSlack R t β h Δ J ≤ 2*Cu*e+192*Cw*X+(2*τ+384*τ*L) := by
    calc
      _ ≤ 2*(Cu*e+τ)+2*((16*Cw*e)*(6*Real.exp L/L)+(192*τ)*L) := by
        exact hslack.trans (add_le_add (mul_le_mul_of_nonneg_left hE0 (by norm_num)) hS')
      _ = _ := by dsimp [X]; ring
  calc
    _ ≤ 2*Cu*e+192*Cw*X+(2*τ+384*τ*L) := hfirst
    _ ≤ (2*Cu+192*Cw)*X+386*Y := by
      have h:=mul_le_mul_of_nonneg_left heX (show 0≤2*Cu by positivity)
      nlinarith only [h,herror]
    _ ≤ C*X+C*Y := add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hY)
    _ = _ := by dsimp [X,Y]; ring

end Erdos1968Tail
