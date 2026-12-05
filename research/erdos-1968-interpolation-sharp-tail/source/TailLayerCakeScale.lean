module
public import TailLayerCakeIntegrals
public import TailWeightLocal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset MeasureTheory
open scoped Classical ENNReal Topology BigOperators

def scalePairEvent {n:ℕ}(R:Row n)(t β h Δ:ℝ)(j:ℕ) : Set (ℝ×ℝ) :=
  {p|scaleZ R h p.1 p.2 < scaleW R t β h Δ j p.1}

def scaleEventIntegral {n:ℕ}(R:Row n)(t β h Δ:ℝ)(j:ℕ)(w:ℝ→ℝ) : ℝ :=
  ∫ p:ℝ×ℝ,pairPoisson h p*w p.1*(scalePairEvent R t β h Δ j).indicator (fun _=>1) p ∂centralPairMeasure

theorem measurable_real_rowG {n:ℕ}(R:Row n) : Measurable (fun y:ℝ=>rowG R (y:ℂ)) := by
  unfold rowG cauchyTransform
  exact Finset.measurable_sum _ fun i _ => measurable_const.div
    (Complex.continuous_ofReal.measurable.sub measurable_const)

theorem layer_measurable_scaleBad {n:ℕ}(R:Row n){t Δ:ℝ}(hΔ:0<Δ)(j:ℕ) :
    MeasurableSet (scaleBad R t Δ j) := by
  have hnon : MeasurableSet {x:ℝ|∀i:Fin n,x≠node R i} := by
    have he : {x:ℝ|∀i:Fin n,x≠node R i}=⋂ i:Fin n, ({node R i}:Set ℝ)ᶜ := by
      ext x; simp
    rw [he]
    exact MeasurableSet.iInter fun i=>(measurableSet_singleton (node R i)).compl
  have hG:=continuous_norm.measurable.comp (measurable_real_rowG R)
  exact measurableSet_Icc.inter (hnon.inter (measurableSet_lt
    (measurable_const.mul hG) (continuous_scaleJ R hΔ j).measurable))

theorem scaleBad_subset_unit {n:ℕ}(R:Row n)(t Δ:ℝ)(j:ℕ) :
    scaleBad R t Δ j⊆Set.Icc (-1:ℝ) 1 := fun _ hx=>hx.1

theorem scaleJ_nonneg {n:ℕ}(R:Row n)(hn:0<n){Δ:ℝ}(hΔ:0<Δ)(j:ℕ)(x:ℝ) :
    0≤scaleJ R Δ j x := by
  by_cases hj:j=0
  · simp [hj,scaleJ]
  · exact (scaleJ_pos R hn hΔ (Nat.pos_of_ne_zero hj) x).le

theorem scaleWeight_nonneg {n:ℕ}(R:Row n)(hn:0<n){Δ:ℝ}(hΔ:0<Δ)(j:ℕ)(x:ℝ) :
    0≤scaleWeight R Δ j x :=
  div_nonneg (rowGamma_pos R hn (scaleEta_pos Δ j) x).le (scaleJ_nonneg R hn hΔ j x)

theorem scaleJ_succ {n:ℕ}(R:Row n)(Δ:ℝ)(j:ℕ)(x:ℝ) :
    scaleJ R Δ (j+1) x=scaleJ R Δ j x+(Δ/scaleR Δ)*rowGamma R (scaleEta Δ (j+1)) x := by
  unfold scaleJ
  rw [Finset.sum_range_succ,mul_add]

theorem continuous_scaleW {n:ℕ}(R:Row n)(hn:0<n){t β h Δ:ℝ}
    (ht:0<t)(hβ:0<β)(hh:0<h)(hΔ:0<Δ)(j:ℕ) :
    Continuous (scaleW R t β h Δ j) :=
  (continuous_scaleJ R hΔ j).div (continuous_const.mul (continuous_rowGamma R hh))
    (fun x=>(mul_pos (mul_pos ht hβ) (rowGamma_pos R hn hh x)).ne')

theorem measurable_pairScaleZ {n:ℕ}(R:Row n){h:ℝ}(hh:0<h) :
    Measurable (fun p:ℝ×ℝ=>scaleZ R h p.1 p.2) :=
  (continuous_norm.measurable.comp ((measurable_real_rowG R).comp measurable_snd)).div
    ((continuous_rowGamma R hh).measurable.comp measurable_fst)

theorem scaleZ_nonneg {n:ℕ}(R:Row n)(hn:0<n){h:ℝ}(hh:0<h)(x y:ℝ) :
    0≤scaleZ R h x y := div_nonneg (norm_nonneg _) (rowGamma_pos R hn hh x).le

theorem scalePairEvent_measurable {n:ℕ}(R:Row n)(hn:0<n){t β h Δ:ℝ}
    (ht:0<t)(hβ:0<β)(hh:0<h)(hΔ:0<Δ)(j:ℕ) :
    MeasurableSet (scalePairEvent R t β h Δ j) :=
  measurableSet_lt (measurable_pairScaleZ R hh)
    ((continuous_scaleW R hn ht hβ hh hΔ j).measurable.comp measurable_fst)

theorem scaleW_mono {n:ℕ}(R:Row n)(hn:0<n){t β h Δ:ℝ}
    (ht:0<t)(hβ:0<β)(hh:0<h)(hΔ:0<Δ)(x:ℝ) :
    Monotone (fun j:ℕ=>scaleW R t β h Δ j x) := by
  apply monotone_nat_of_le_succ
  intro j
  unfold scaleW
  apply div_le_div_of_nonneg_right _ (mul_pos (mul_pos ht hβ) (rowGamma_pos R hn hh x)).le
  rw [scaleJ_succ]
  exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hΔ.le (Real.exp_pos _).le)
    (rowGamma_pos R hn (scaleEta_pos _ _) x).le)

theorem scaleW_step {n:ℕ}(R:Row n)(hn:0<n){t β h Δ:ℝ}
    (ht:0<t)(hβ:0<β)(hh:0<h)(hΔ:0<Δ)(j:ℕ)(x:ℝ) :
    scaleW R t β h Δ (j+1) x-scaleW R t β h Δ j x =
      (Δ/scaleR Δ)*scaleW R t β h Δ (j+1) x*scaleWeight R Δ (j+1) x := by
  have H:0<t*β*rowGamma R h x := mul_pos (mul_pos ht hβ) (rowGamma_pos R hn hh x)
  have J:0<scaleJ R Δ (j+1) x:=scaleJ_pos R hn hΔ (by omega) x
  have he : scaleJ R Δ (j+1) x-scaleJ R Δ j x =
      (Δ/scaleR Δ)*rowGamma R (scaleEta Δ (j+1)) x := by rw [scaleJ_succ]; ring
  calc
    _ = (scaleJ R Δ (j+1) x-scaleJ R Δ j x)/(t*β*rowGamma R h x) := by
      unfold scaleW; rw [sub_div]
    _ = ((Δ/scaleR Δ)*rowGamma R (scaleEta Δ (j+1)) x)/(t*β*rowGamma R h x) := by rw [he]
    _ = _ := by unfold scaleW scaleWeight; field_simp [H.ne',J.ne'] <;> ring

private theorem scaleSlack_pair_integrable {n:ℕ}(R:Row n)(hn:0<n){t β h Δ:ℝ}
    (ht:0<t)(hβ:0<β)(hh:0<h)(hΔ:0<Δ)(j:ℕ) :
    Integrable (fun p:ℝ×ℝ=>pairPoisson h p*max 0 (min 2 (scaleW R t β h Δ j p.1)-scaleZ R h p.1 p.2))
      centralPairMeasure := by
  have hmW : Measurable (fun p:ℝ×ℝ => scaleW R t β h Δ j p.1) :=
    (continuous_scaleW R hn ht hβ hh hΔ j).measurable.comp measurable_fst
  have hmZ := measurable_pairScaleZ R hh
  have hm : Measurable (fun p:ℝ×ℝ=>pairPoisson h p*max 0 (min 2 (scaleW R t β h Δ j p.1)-scaleZ R h p.1 p.2)) := by
    exact ((poissonKernel_continuous hh).measurable.comp (measurable_fst.sub measurable_snd)).mul
      (measurable_const.max ((measurable_const.min hmW).sub hmZ))
  have hi := pairPoisson_mul_fst_integrable hh (fun _=>2) measurable_const
    (continuousOn_const.integrableOn_compact (show IsCompact centralInterval from isCompact_Icc)) (fun _=>by norm_num)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with p
  have hp:0≤pairPoisson h p:=poissonKernel_nonneg hh.le _
  have H : max 0 (min 2 (scaleW R t β h Δ j p.1)-scaleZ R h p.1 p.2)≤2 := by
    exact max_le (by norm_num) (by linarith [min_le_left (2:ℝ) (scaleW R t β h Δ j p.1),scaleZ_nonneg R hn hh p.1 p.2])
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (le_max_left _ _))]
  exact mul_le_mul_of_nonneg_left H hp

theorem scaleSlack_eq_pair_integral {n:ℕ}(R:Row n)(hn:0<n){t β h Δ:ℝ}
    (ht:0<t)(hβ:0<β)(hh:0<h)(hΔ:0<Δ)(j:ℕ) :
    scaleSlack R t β h Δ j =
      ∫ p:ℝ×ℝ,pairPoisson h p*max 0 (min 2 (scaleW R t β h Δ j p.1)-scaleZ R h p.1 p.2) ∂centralPairMeasure := by
  have hi:=scaleSlack_pair_integrable R hn ht hβ hh hΔ j
  unfold centralPairMeasure at hi ⊢
  rw [integral_prod _ hi] <;> rfl

/-- Integration of the finite pointwise telescope. The early block costs
only its final event, and each later mesh point only its relative increment. -/
theorem scaleSlack_le_finite_events {n:ℕ}(R:Row n)(hn:0<n){t β h Δ:ℝ}
    (ht:0<t)(hβ:0<β)(hh:0<h)(hΔ:0<Δ){j J:ℕ}(hj:j≤J) :
    scaleSlack R t β h Δ J ≤
      2*scaleEventIntegral R t β h Δ j (fun _=>1)+
      2*(Δ/scaleR Δ)*∑ k∈Finset.Ico j J,
        scaleEventIntegral R t β h Δ (k+1) (scaleWeight R Δ (k+1)) := by
  let b:=Δ/scaleR Δ
  have hb:0≤b:=div_nonneg hΔ.le (Real.exp_pos _).le
  let F0 : ℝ×ℝ→ℝ:=fun p=>pairPoisson h p*1*(scalePairEvent R t β h Δ j).indicator (fun _=>1) p
  let F : ℕ→ℝ×ℝ→ℝ:=fun k p=>pairPoisson h p*scaleWeight R Δ (k+1) p.1*
    (scalePairEvent R t β h Δ (k+1)).indicator (fun _=>1) p
  have hF0:Integrable F0 centralPairMeasure :=
    pairPoisson_mul_fst_event_integrable hh (fun _=>1) measurable_const
      (continuousOn_const.integrableOn_compact (show IsCompact centralInterval from isCompact_Icc)) (fun _=>by norm_num)
      (scalePairEvent_measurable R hn ht hβ hh hΔ j)
  have hF (k:ℕ) : Integrable (F k) centralPairMeasure := by
    have hc:=continuous_scaleWeight R hn hΔ (show 0<k+1 by omega)
    exact pairPoisson_mul_fst_event_integrable hh _ hc.measurable
      (hc.continuousOn.integrableOn_compact (show IsCompact centralInterval from isCompact_Icc))
      (scaleWeight_nonneg R hn hΔ (k+1)) (scalePairEvent_measurable R hn ht hβ hh hΔ (k+1))
  have hs : Integrable (fun p=>∑ k∈Finset.Ico j J,F k p) centralPairMeasure :=
    integrable_finsetSum _ fun k _=>hF k
  have hmaj : Integrable (fun p=>2*F0 p+2*b*∑ k∈Finset.Ico j J,F k p) centralPairMeasure :=
    (hF0.const_mul 2).add (hs.const_mul (2*b))
  rw [scaleSlack_eq_pair_integral R hn ht hβ hh hΔ]
  calc
    _ ≤ ∫ p:ℝ×ℝ,2*F0 p+2*b*∑ k∈Finset.Ico j J,F k p ∂centralPairMeasure := by
      apply integral_mono (scaleSlack_pair_integrable R hn ht hβ hh hΔ J) hmaj
      intro p
      let W : ℕ→ℝ:=fun k=>scaleW R t β h Δ k p.1
      let w : ℕ→ℝ:=fun k=>scaleWeight R Δ k p.1
      let Z := scaleZ R h p.1 p.2
      have hp:0≤pairPoisson h p:=poissonKernel_nonneg hh.le _
      have hLayer := finite_layercake_bound (W:=W) (w:=w) (b:=b) (Z:=Z) hj
        (scaleW_mono R hn ht hβ hh hΔ p.1) (by simp [W,scaleW,scaleJ])
        (scaleZ_nonneg R hn hh p.1 p.2) hb
        (fun k _=>scaleW_step R hn ht hβ hh hΔ k p.1)
        (fun k=>scaleWeight_nonneg R hn hΔ k p.1)
      calc
        _ ≤ pairPoisson h p*(2*(if Z<W j then 1 else 0)+
            2*b*∑ k∈Finset.Ico j J,w (k+1)*(if Z<W (k+1) then 1 else 0)) :=
          mul_le_mul_of_nonneg_left hLayer hp
        _ = _ := by
          have he0 : F0 p=pairPoisson h p*(if Z<W j then 1 else 0) := by
            simp [F0,scalePairEvent,Set.indicator_apply,Z,W]
          have he (k:ℕ) : F k p=pairPoisson h p*(w (k+1)*(if Z<W (k+1) then 1 else 0)) := by
            simp [F,scalePairEvent,Set.indicator_apply,Z,W,w,mul_assoc]
          change _=2*F0 p+2*b*∑ k∈Finset.Ico j J,F k p
          rw [he0]
          simp_rw [he]
          rw [←Finset.mul_sum]
          ring
    _ = _ := by
      rw [integral_add (hF0.const_mul 2) (hs.const_mul (2*b)),integral_const_mul,integral_const_mul,
        integral_finsetSum _ (fun k _=>hF k)]
      all_goals rfl

end Erdos1968Tail
