module
public import TailRampInterpolation
public import TailWeightLocal
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory
open scoped Classical BigOperators ENNReal Topology Polynomial Interval

def tailGridCount (η:ℝ):ℕ := ⌈16/η⌉₊
def tailGridLength (η:ℝ):ℝ := 2/(tailGridCount η:ℝ)
def tailGridCenter (η:ℝ)(k:ℕ):ℝ := -1+tailGridLength η*(k:ℝ)
def tailGridCell (η:ℝ)(k:ℕ):Set ℝ := Icc (tailGridCenter η k) (tailGridCenter η (k+1))

theorem tailGridCount_pos {η:ℝ}(hη:0<η) : 0<tailGridCount η := by
  have h:=Nat.le_ceil (16/η)
  have hpos:0<(tailGridCount η:ℝ):=(div_pos (by norm_num) hη).trans_le h
  exact_mod_cast hpos

theorem tailGridLength_pos {η:ℝ}(hη:0<η) : 0<tailGridLength η :=
  div_pos (by norm_num) (by exact_mod_cast tailGridCount_pos hη)

theorem tailGridLength_le {η:ℝ}(hη:0<η) : tailGridLength η≤η/8 := by
  have hM:0<(tailGridCount η:ℝ):=by exact_mod_cast tailGridCount_pos hη
  have hc:=Nat.le_ceil (16/η)
  change 16/η≤(tailGridCount η:ℝ) at hc
  have hh:16≤(tailGridCount η:ℝ)*η:=(div_le_iff₀ hη).mp hc
  unfold tailGridLength
  apply (div_le_iff₀ hM).mpr
  nlinarith only [hh]

theorem tailGridLength_inv_le {η:ℝ}(hη:0<η)(hη1:η≤1) :
    (tailGridLength η)⁻¹≤9/η := by
  have hc:=Nat.ceil_lt_add_one (show 0≤16/η by positivity)
  change (tailGridCount η:ℝ)<16/η+1 at hc
  have h1:1≤1/η := (le_div_iff₀ hη).2 (by simpa using hη1)
  unfold tailGridLength
  rw [inv_div]
  simp only [div_eq_mul_inv,one_mul] at hc h1 ⊢
  linarith

theorem tailGridCenter_zero (η:ℝ) : tailGridCenter η 0= -1 := by simp [tailGridCenter]
theorem tailGridCenter_end {η:ℝ}(hη:0<η) : tailGridCenter η (tailGridCount η)=1 := by
  have hM:0<(tailGridCount η:ℝ):=by exact_mod_cast tailGridCount_pos hη
  unfold tailGridCenter tailGridLength
  rw [div_mul_cancel₀ _ hM.ne']
  norm_num

theorem tailGridCenter_step (η:ℝ)(k:ℕ) :
    tailGridCenter η (k+1)-tailGridCenter η k=tailGridLength η := by
  unfold tailGridCenter
  push_cast
  ring

theorem tailGridCenter_mono {η:ℝ}(hη:0<η) : Monotone (tailGridCenter η) := by
  intro d e h
  unfold tailGridCenter
  exact add_le_add_right (mul_le_mul_of_nonneg_left (show (d:ℝ)≤(e:ℝ) by exact_mod_cast h) (tailGridLength_pos hη).le) _

theorem tailGridCell_subset {η:ℝ}(hη:0<η){k:ℕ}(hk:k<tailGridCount η) :
    tailGridCell η k⊆Icc (-1:ℝ) 1 := by
  intro x hx
  have h0:tailGridCenter η 0≤tailGridCenter η k:=tailGridCenter_mono hη (Nat.zero_le _)
  have h1:tailGridCenter η (k+1)≤tailGridCenter η (tailGridCount η):=
    tailGridCenter_mono hη hk
  rw [tailGridCenter_zero] at h0
  rw [tailGridCenter_end hη] at h1
  exact ⟨h0.trans hx.1,hx.2.trans h1⟩

theorem tailGridCell_dist_le {η:ℝ}(hη:0<η)(k:ℕ){x y:ℝ}
    (hx:x∈tailGridCell η k)(hy:y∈tailGridCell η k) : |x-y|≤η := by
  have h:=tailGridLength_le hη
  have hstep:=tailGridCenter_step η k
  exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

private theorem tailGrid_cover_prefix {η:ℝ}(hη:0<η)(m:ℕ)(hm:0<m)
    {x:ℝ}(hx:x∈Icc (tailGridCenter η 0) (tailGridCenter η m)) :
    ∃ k<m,x∈tailGridCell η k := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h:x≤tailGridCenter η m
    · by_cases hm':m=0
      · subst m
        exact ⟨0,by omega,hx⟩
      · obtain ⟨k,hk,hxk⟩:=ih (Nat.pos_of_ne_zero hm') ⟨hx.1,h⟩
        exact ⟨k,by omega,hxk⟩
    · exact ⟨m,by omega,⟨le_of_not_ge h,hx.2⟩⟩

theorem tailGrid_cover {η:ℝ}(hη:0<η){x:ℝ}(hx:x∈Icc (-1:ℝ) 1) :
    ∃ k<tailGridCount η,x∈tailGridCell η k := by
  apply tailGrid_cover_prefix hη _ (tailGridCount_pos hη)
  rwa [tailGridCenter_zero,tailGridCenter_end hη]

private theorem tailGridCell_real_measure {η:ℝ}(hη:0<η)(k:ℕ) :
    volume.real (tailGridCell η k)=tailGridLength η := by
  rw [tailGridCell,measureReal_def,Real.volume_Icc,tailGridCenter_step,
    ENNReal.toReal_ofReal (tailGridLength_pos hη).le]

private theorem tailGrid_sum_integral {η:ℝ}(hη:0<η)(f:ℝ→ℝ)(hf:Continuous f) :
    ∑ k ∈ range (tailGridCount η), (∫ x in tailGridCell η k,f x) =
      ∫ x in Icc (-1:ℝ) 1,f x := by
  have hEq (k:ℕ) : (∫ x in tailGridCell η k,f x) =
      ∫ x in tailGridCenter η k..tailGridCenter η (k+1),f x := by
    rw [tailGridCell,intervalIntegral.integral_of_le (tailGridCenter_mono hη (Nat.le_succ k)),
      integral_Icc_eq_integral_Ioc]
  have hsum (m:ℕ) :
      ∑ k ∈ range m,(∫ x in tailGridCell η k,f x)=
        ∫ x in tailGridCenter η 0..tailGridCenter η m,f x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih,hEq]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  rw [hsum,tailGridCenter_zero,tailGridCenter_end hη,intervalIntegral.integral_of_le (by norm_num),
    integral_Icc_eq_integral_Ioc]

theorem measurable_rowGReal {n:ℕ}(R:Row n) : Measurable (rowGReal R) := by
  unfold rowGReal
  apply Finset.measurable_sum
  intro i _
  fun_prop

theorem measurable_scaleBad {n:ℕ}(R:Row n)(t:ℝ){Δ:ℝ}(hΔ:0<Δ)(j:ℕ) :
    MeasurableSet (scaleBad R t Δ j) := by
  have hm : Measurable (fun x:ℝ=>t*‖rowG R (x:ℂ)‖) := by
    simp only [rowG_real_eq,Complex.norm_real,Real.norm_eq_abs]
    exact measurable_const.mul (continuous_abs.measurable.comp (measurable_rowGReal R))
  have he : scaleBad R t Δ j = (Icc (-1:ℝ) 1) ∩
      (⋂ i : Fin n,{x:ℝ | x≠node R i}) ∩
      {x:ℝ | t*‖rowG R (x:ℂ)‖<scaleJ R Δ j x} := by
    ext x
    simp only [scaleBad,mem_setOf_eq,mem_inter_iff,mem_iInter]
    tauto
  rw [he]
  exact (measurableSet_Icc.inter (MeasurableSet.iInter fun i=>
    (measurableSet_singleton (node R i)).compl)).inter
      (measurableSet_lt hm (continuous_scaleJ R hΔ j).measurable)

theorem scaleBad_cell_measure {n:ℕ}(R:Row n)(hn:0<n)
    {A Δ:ℝ}(hA:0<A)(hΔ:0<Δ)(j k:ℕ) :
    volume.real (scaleBad R (Real.pi*A/2) Δ j ∩ tailGridCell (scaleEta Δ j) k)≤
      2*rowTail R A := by
  let η:=scaleEta Δ j
  have hη:=scaleEta_pos Δ j
  let p:=tailRampPoly R η (tailGridCenter η k)
  let q:=tailRampPoly R η (tailGridCenter η (k+1))
  let S : Set ℝ := {x | x∈Icc (-1:ℝ) 1 ∧ A < |p.eval x|}
  let T : Set ℝ := {x | x∈Icc (-1:ℝ) 1 ∧ A < |q.eval x|}
  have hST : scaleBad R (Real.pi*A/2) Δ j ∩ tailGridCell η k⊆S∪T := by
    intro x hx
    have hlen:=tailGridLength_le hη
    have hstep:=tailGridCenter_step η k
    have hcd:tailGridCenter η k<tailGridCenter η (k+1):=by
      linarith [tailGridLength_pos hη]
    have hgood:=scaleBad_adjacent_ramp R hn hA hΔ j hx.2.1 hx.2.2 hcd
      (hstep ▸ hlen) hx.1
    rcases hgood with hp|hq
    · exact Or.inl ⟨hx.1.1,hp⟩
    · exact Or.inr ⟨hx.1.1,hq⟩
  have hfin : volume (S∪T)≠∞ := by
    have hh : volume (Icc (-1:ℝ) 1)≠∞ := isCompact_Icc.measure_lt_top.ne
    apply ne_top_of_le_ne_top hh
    exact measure_mono (fun x hx=>hx.elim And.left And.left)
  calc
    _ ≤ volume.real (S∪T) := measureReal_mono hST hfin
    _ ≤ volume.real S+volume.real T := measureReal_union_le _ _
    _ ≤ rowTail R A+rowTail R A := add_le_add
      (tailMeasure_le_rowTail (tailRampPoly_admissible R hn η _))
      (tailMeasure_le_rowTail (tailRampPoly_admissible R hn η _))
    _ = _ := by ring

/-- Weighted finite grid lemma. The overlap of closed grid cells is
endpoint-null; the integrals telescope exactly. Neighboring weights
need only satisfy a factor-16 comparison, with no differentiability. -/
theorem tail_weighted_grid_bound {η e:ℝ}(hη:0<η)(he:0≤e)
    (B:Set ℝ)(hBm:MeasurableSet B)(hB:B⊆Icc (-1:ℝ) 1)
    (f:ℝ→ℝ)(hf:Continuous f)(hf0:∀ x,0≤f x)
    (hcomp:∀ {x y:ℝ},|x-y|≤η→f x≤16*f y)
    (hb:∀ k<tailGridCount η, volume.real (B∩tailGridCell η k)≤2*e) :
    (∫ x in B,f x) ≤ (32*e*(tailGridLength η)⁻¹)*
      ∫ x in Icc (-1:ℝ) 1,f x := by
  let M:=tailGridCount η
  let l:=tailGridLength η
  let C:=tailGridCell η
  have hl:0<l:=tailGridLength_pos hη
  have hC (k:ℕ):MeasurableSet (C k):=measurableSet_Icc
  have hCfin (k:ℕ):volume (C k)≠∞:=isCompact_Icc.measure_lt_top.ne
  have hBCfin (k:ℕ):volume (B∩C k)≠∞:=ne_top_of_le_ne_top (hCfin k) (measure_mono inter_subset_right)
  have hI : IntegrableOn f (Icc (-1:ℝ) 1) volume:=hf.continuousOn.integrableOn_compact isCompact_Icc
  have hInt (k:ℕ)(hk:k<M):IntegrableOn f (C k) volume:=
    hI.mono_set (tailGridCell_subset hη hk)
  have hBC (k:ℕ):MeasurableSet (B∩C k):=hBm.inter (hC k)
  have hBCint (k:ℕ)(hk:k<M):IntegrableOn f (B∩C k) volume:=
    (hInt k hk).mono_set inter_subset_right
  have hCell (k:ℕ)(hk:k<M)(x:ℝ)(hx:x∈C k) :
      f x≤16*(∫ y in C k,f y)/l := by
    have hmon := setIntegral_mono_on
      (integrableOn_const (C:=f x) (hCfin k))
      ((hInt k hk).const_mul 16) (hC k)
      (fun y hy=>hcomp (tailGridCell_dist_le hη k hx hy))
    rw [setIntegral_const,smul_eq_mul,tailGridCell_real_measure hη k,integral_const_mul] at hmon
    apply (le_div_iff₀ hl).mpr
    linarith only [hmon]
  have hterm (k:ℕ)(hk:k∈range M) :
      (∫ x in B∩C k,f x) ≤ (32*e*l⁻¹)*(∫ y in C k,f y) := by
    have hfi:=hBCint k (mem_range.mp hk)
    have hconst:IntegrableOn (fun _ : ℝ=>16*(∫ y in C k,f y)/l) (B∩C k) volume :=
      integrableOn_const (hBCfin k)
    have hmono := setIntegral_mono_on hfi hconst (hBC k) fun x hx=>hCell k (mem_range.mp hk) x hx.2
    rw [setIntegral_const,smul_eq_mul] at hmono
    apply hmono.trans
    have hnn:0≤16*(∫ y in C k,f y)/l:=div_nonneg
      (mul_nonneg (by norm_num) (integral_nonneg hf0)) hl.le
    calc
      _ ≤ (2*e)*(16*(∫ y in C k,f y)/l) :=
        mul_le_mul_of_nonneg_right (hb k (mem_range.mp hk)) hnn
      _ = _ := by ring
  have hsumInt : Integrable (fun x:ℝ=>∑ k∈range M, (B∩C k).indicator f x) volume := by
    apply integrable_finsetSum
    intro k hk
    exact (integrable_indicator_iff (hBC k)).2 (hBCint k (mem_range.mp hk))
  have hbind : Integrable (B.indicator f) volume :=
    (integrable_indicator_iff hBm).2 (hI.mono_set hB)
  have hpt (x:ℝ) : B.indicator f x≤∑ k∈range M,(B∩C k).indicator f x := by
    have hnon (k:ℕ) : 0≤(B∩C k).indicator f x:=by
      by_cases hx:x∈B∩C k <;> simp [hx,hf0]
    by_cases hx:x∈B
    · obtain ⟨k,hk,hkx⟩:=tailGrid_cover hη (hB hx)
      rw [indicator_of_mem hx,←indicator_of_mem (show x∈B∩C k from ⟨hx,hkx⟩) (f:=f)]
      exact Finset.single_le_sum (fun k _=>hnon k) (mem_range.mpr hk)
    · rw [indicator_of_notMem hx]
      exact sum_nonneg fun k _=>hnon k
  have hm:=integral_mono hbind hsumInt hpt
  rw [integral_indicator hBm,integral_finsetSum _ (fun k hk=>
    (integrable_indicator_iff (hBC k)).2 (hBCint k (mem_range.mp hk)))] at hm
  simp_rw [integral_indicator (hBC _)] at hm
  calc
    _ ≤ ∑ k∈range M,(∫ x in B∩C k,f x) := hm
    _ ≤ ∑ k∈range M,(32*e*l⁻¹)*(∫ y in C k,f y) := sum_le_sum hterm
    _ = _ := by rw [←Finset.mul_sum,tailGrid_sum_integral hη f hf]

/-- Weighted actual bad-set estimate before the total derivative weight
bound. This is a finite family of true interpolation polynomials. -/
theorem row_weighted_bad_grid {n:ℕ}(R:Row n)(hn:0<n)
    {A Δ:ℝ}(hA:0<A)(hΔ:0<Δ)(j:ℕ)(hj:0<j) :
    (∫ x in scaleBad R (Real.pi*A/2) Δ j, scaleWeight R Δ j x) ≤
      (288*rowTail R A*Real.exp (scaleL Δ j))*
        ∫ x in Icc (-1:ℝ) 1,scaleWeight R Δ j x := by
  let η:=scaleEta Δ j
  have hη:=scaleEta_pos Δ j
  have hη1:=scaleEta_le_one hΔ.le j
  have hb:=tail_weighted_grid_bound hη (rowTail_nonneg hn R A)
    (scaleBad R (Real.pi*A/2) Δ j) (measurable_scaleBad R _ hΔ j)
    (fun x hx=>hx.1) (scaleWeight R Δ j) (continuous_scaleWeight R hn hΔ hj)
    (fun x=>div_nonneg (rowGamma_pos R hn hη x).le (scaleJ_pos R hn hΔ hj x).le)
    (fun {_ _} h=>scaleWeight_near_le R hn hΔ hj h)
    (fun k _=>scaleBad_cell_measure R hn hA hΔ j k)
  have hInv:=tailGridLength_inv_le hη hη1
  have he : 9/η=9*Real.exp (scaleL Δ j) := by
    rw [div_eq_mul_inv]
    simp only [η,scaleEta,Real.exp_neg,inv_inv]
  rw [he] at hInv
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg
    (fun x=>div_nonneg (rowGamma_pos R hn hη x).le (scaleJ_pos R hn hΔ hj x).le))
  have h:=mul_le_mul_of_nonneg_left hInv (mul_nonneg (by norm_num : (0:ℝ)≤32) (rowTail_nonneg hn R A))
  nlinarith only [h]

/-- Uniform unweighted bad-set bound on a bounded logarithmic scale. -/
theorem row_unweighted_bad_bound :
    ∃ C:ℝ,0<C ∧ ∀ {n:ℕ}(R:Row n)(hn:0<n) {A Δ:ℝ}
      (hA:0<A)(hΔ:0<Δ)(hΔ1:Δ≤1)(j:ℕ)(hj:0<j)
      (hL:scaleL Δ j≤2),
      volume.real (scaleBad R (Real.pi*A/2) Δ j)≤C*rowTail R A := by
  refine ⟨576*Real.exp 2,by positivity,?_⟩
  intro n R hn A Δ hA hΔ hΔ1 j hj hL
  let η:=scaleEta Δ j
  have hη:=scaleEta_pos Δ j
  have hη1:=scaleEta_le_one hΔ.le j
  have hb:=tail_weighted_grid_bound hη (rowTail_nonneg hn R A)
    (scaleBad R (Real.pi*A/2) Δ j) (measurable_scaleBad R _ hΔ j)
    (fun x hx=>hx.1) (fun _:ℝ=>(1:ℝ)) continuous_const
    (fun _=>zero_le_one) (fun {_ _} _=>by norm_num)
    (fun k _=>scaleBad_cell_measure R hn hA hΔ j k)
  have hI : volume.real (Icc (-1:ℝ) 1)=2 := by
    rw [measureReal_def,Real.volume_Icc,show (1:ℝ)-(-1)=2 by norm_num,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤2)]
  simp only [setIntegral_const,smul_eq_mul,mul_one,hI] at hb
  have hInv:=tailGridLength_inv_le hη hη1
  have he : 9/η=9*Real.exp (scaleL Δ j) := by
    rw [div_eq_mul_inv]
    simp only [η,scaleEta,Real.exp_neg,inv_inv]
  rw [he] at hInv
  have hmul:=mul_le_mul_of_nonneg_left
    (hInv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL) (by norm_num)))
    (rowTail_nonneg hn R A)
  nlinarith only [hb,hmul]

end Erdos1968Tail
