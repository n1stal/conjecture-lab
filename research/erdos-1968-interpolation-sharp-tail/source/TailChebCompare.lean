module
public import TailChebKernel
public import Mathlib.Data.Fin.Rev

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter Finset Polynomial MeasureTheory Complex Metric
open scoped BigOperators Classical ENNReal Topology Polynomial
open Erdos1991Cesaro

theorem chebGrid_mono {n:ℕ} (hn:0<n) : Monotone (chebGrid n) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (chebH_pos hn).le

theorem chebCell_mid_dist {n:ℕ} (hn:0<n) {i:ℕ} {t:ℝ} (ht:t∈Set.Icc (chebGrid n i) (chebGrid n (i+1))) :
    |t-chebMid n i|≤chebH n := by
  rw [chebMid_eq,abs_le]
  have he:=chebGrid_succ n i
  constructor <;> linarith [ht.1,ht.2,chebH_pos hn]

theorem chebCell_integral_sum {n:ℕ} (hn:0<n) {f:ℝ→ℝ} (hf:Continuous f) :
    (∑ i:Fin (n+n), ∫ t in chebGrid n i.val..chebGrid n (i.val+1),f t)=
    ∫ t in 0..2*Real.pi,f t := by
  rw [Finset.sum_fin_eq_sum_range]
  have he : (∑ i∈Finset.range (n+n), if h:i<n+n then ∫ t in chebGrid n (⟨i,h⟩:Fin (n+n)).val..chebGrid n ((⟨i,h⟩:Fin (n+n)).val+1),f t else 0)=
      ∑ i∈Finset.range (n+n), ∫ t in chebGrid n i..chebGrid n (i+1),f t := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  rw [he,intervalIntegral.sum_integral_adjacent_intervals (fun k _=>hf.intervalIntegrable _ _),
    chebGrid_zero,chebGrid_end hn]

theorem chebStep_mul_integrable {n:ℕ} (hn:0<n) (q:Fin (n+n)→ℝ) {f:ℝ→ℝ} (hf:Continuous f) :
    IntervalIntegrable (fun t=>chebStep n q t*f t) volume 0 (2*Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0:ℝ)≤2*Real.pi)]
  have he : (fun t=>chebStep n q t*f t)=
      fun t=>∑ i:Fin (n+n),(chebCell n i.val).indicator (fun u=>q i*f u) t := by
    funext t
    unfold chebStep
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:t∈chebCell n i.val <;> simp [hi]
  rw [he]
  apply integrable_finsetSum
  intro i _
  have hcell:MeasurableSet (chebCell n i.val):=measurableSet_Ioc
  rw [integrable_indicator_iff hcell]
  change Integrable (fun u=>q i*f u) ((volume.restrict (Set.Ioc 0 (2*Real.pi))).restrict (chebCell n i.val))
  rw [Measure.restrict_restrict hcell,Set.inter_eq_left.mpr (chebCell_subset_circle hn i)]
  exact (continuous_const.mul hf).integrableOn_Ioc

theorem chebStep_integral_sum {n:ℕ} (hn:0<n) (q:Fin (n+n)→ℝ) {f:ℝ→ℝ} (hf:Continuous f) :
    (∫ t in 0..2*Real.pi,chebStep n q t*f t)=
      ∑ i:Fin (n+n),q i*(∫ t in chebGrid n i.val..chebGrid n (i.val+1),f t) := by
  rw [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*Real.pi)]
  have he : (fun t=>chebStep n q t*f t)=
      fun t=>∑ i:Fin (n+n),(chebCell n i.val).indicator (fun u=>q i*f u) t := by
    funext t
    unfold chebStep
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:t∈chebCell n i.val <;> simp [hi]
  rw [he]
  have hi (i:Fin (n+n)) : Integrable ((chebCell n i.val).indicator (fun u=>q i*f u))
      (volume.restrict (Set.Ioc 0 (2*Real.pi))) := by
    have hcell:MeasurableSet (chebCell n i.val):=measurableSet_Ioc
    rw [integrable_indicator_iff hcell]
    change Integrable (fun u=>q i*f u) ((volume.restrict (Set.Ioc 0 (2*Real.pi))).restrict (chebCell n i.val))
    rw [Measure.restrict_restrict hcell,Set.inter_eq_left.mpr (chebCell_subset_circle hn i)]
    exact (continuous_const.mul hf).integrableOn_Ioc
  rw [integral_finsetSum _ (fun i _=>hi i)]
  apply Finset.sum_congr rfl
  intro i _
  have hcell:MeasurableSet (chebCell n i.val):=measurableSet_Ioc
  rw [integral_indicator hcell,Measure.restrict_restrict hcell,
    Set.inter_eq_left.mpr (chebCell_subset_circle hn i)]
  unfold chebCell
  rw [←intervalIntegral.integral_of_le (chebGrid_mono hn (Nat.le_succ i.val)),
    intervalIntegral.integral_const_mul]

theorem chebReflect_formula {n:ℕ} (hn:0<n) (p:ℝ[X]) (θ:ℝ) :
    (∑ i:Fin (n+n),chebReflectData p i*tailCot (chebMid n i.val-θ))=
      ∑ i:Fin n,chebSignedData p i*(tailCot (chebAngle i-θ)+tailCot (chebAngle i+θ)) := by
  rw [Fin.sum_univ_add]
  simp_rw [mul_add,Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [chebReflectData,dif_pos (by simpa using i.isLt)]
    have he : chebMid n (Fin.castAdd n i).val=chebAngle i := by
      simp only [Fin.val_castAdd,chebMid,chebH,chebAngle]
      ring
    rw [he]
    have hi : (⟨(Fin.castAdd n i).val,by simpa using i.isLt⟩:Fin n)=i := by apply Fin.ext; simp
    rw [hi]
  · calc
      _ = ∑ i:Fin n,chebSignedData p (Fin.rev i)*tailCot (chebAngle (Fin.rev i)+θ) := by
        apply Finset.sum_congr rfl
        intro i _
        have hlt : ¬ (Fin.natAdd n i).val<n := by simp <;> omega
        rw [chebReflectData,dif_neg hlt]
        have hi : (⟨n+n-1-(Fin.natAdd n i).val,by omega⟩:Fin n)=Fin.rev i := by
          apply Fin.ext
          simp [Fin.rev]
          omega
        rw [hi]
        have hn0:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
        have hsum : (i.val:ℝ)+(Fin.rev i).val+1=n := by
          have hnat : i.val+(Fin.rev i).val+1=n := by simp [Fin.rev]; omega
          exact_mod_cast hnat
        have he : chebMid n (Fin.natAdd n i).val=2*Real.pi-chebAngle (Fin.rev i) := by
          unfold chebMid chebH chebAngle
          simp only [Fin.val_natAdd,Nat.cast_add]
          field_simp [hn0]
          nlinarith [congrArg (fun z:ℝ=>Real.pi*z) hsum]
        rw [he,show 2*Real.pi-chebAngle (Fin.rev i)-θ = -(chebAngle (Fin.rev i)+θ)+2*Real.pi by ring,
          tailCot_periodic,tailCot_neg]
        ring
      _ = _ := Function.Bijective.sum_comp Fin.rev_bijective (fun i:Fin n=>chebSignedData p i*tailCot (chebAngle i+θ))

theorem chebSigned_full_formula {n:ℕ} (hn:0<n) (p:ℝ[X]) (hp:p.natDegree<n)
    (θ:ℝ) (hne:∀ i:Fin n,Real.cos θ≠node (chebRow n) i) :
    p.eval (Real.cos θ)=Real.cos ((n:ℝ)*θ)*((2*(n:ℝ))⁻¹*
      ∑ i:Fin (n+n),chebReflectData p i*tailCot (chebMid n i.val-θ)) := by
  rw [chebReflect_formula hn,chebSum_pair_formula hn p hp θ hne]

private theorem chebCell_inv_compare {n:ℕ} (hn:7≤n) (θ:ℝ) (i:Fin (n+n)) :
    chebH n/(chebDen (chebH n) (chebMid n i.val-θ))≤
      10*(∫ t in chebGrid n i.val..chebGrid n (i.val+1),
        (chebDen (chebH n) (t-θ))⁻¹) := by
  have hh:=chebH_small hn
  have hc : Continuous (fun t=>(chebDen (chebH n) (t-θ))⁻¹) :=
    ((chebDen_continuous _).comp (continuous_id.sub continuous_const)).inv₀
      (fun t=>(chebDen_pos hh.1 (by linarith [hh.2]) _).ne')
  have hab:=chebGrid_mono (by omega : 0<n) (Nat.le_succ i.val)
  have hpt : ∀ t∈Set.Icc (chebGrid n i.val) (chebGrid n (i.val+1)),
      (chebDen (chebH n) (chebMid n i.val-θ))⁻¹≤10*(chebDen (chebH n) (t-θ))⁻¹ := by
    intro t ht
    have hdist : |(t-θ)-(chebMid n i.val-θ)|≤chebH n := by
      rw [sub_sub_sub_cancel_right]
      exact chebCell_mid_dist (by omega) ht
    have h := chebDen_compare hh.1 (by linarith [hh.2]) hdist
    rw [←one_div,←one_div,mul_one_div]
    exact (div_le_div_iff₀ (chebDen_pos hh.1 (by linarith [hh.2]) _) (chebDen_pos hh.1 (by linarith [hh.2]) _)).2 (by linarith)
  have he := intervalIntegral.integral_mono_on (μ:=volume) hab intervalIntegrable_const ((continuous_const.mul hc).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const] at he
  change (chebGrid n (i.val+1)-chebGrid n i.val) • (chebDen (chebH n) (chebMid n i.val-θ))⁻¹ ≤
      ∫ t in chebGrid n i.val..chebGrid n (i.val+1),10*(chebDen (chebH n) (t-θ))⁻¹ at he
  rw [intervalIntegral.integral_const_mul,chebGrid_succ,add_sub_cancel_left,smul_eq_mul] at he
  simpa [div_eq_mul_inv,chebGrid_succ] using he

theorem chebCell_inv_sum {n:ℕ} (hn:7≤n) (θ:ℝ) :
    (∑ i:Fin (n+n),chebH n/(chebDen (chebH n) (chebMid n i.val-θ)))≤20*Real.pi/chebH n := by
  have hh:=chebH_small hn
  have hc : Continuous (fun t=>(chebDen (chebH n) (t-θ))⁻¹) :=
    ((chebDen_continuous _).comp (continuous_id.sub continuous_const)).inv₀
      (fun t=>(chebDen_pos hh.1 (by linarith [hh.2]) _).ne')
  calc
    _≤∑ i:Fin (n+n),10*(∫ t in chebGrid n i.val..chebGrid n (i.val+1),
      (chebDen (chebH n) (t-θ))⁻¹) := Finset.sum_le_sum fun i _=>chebCell_inv_compare hn θ i
    _=10*(∫ t in 0..2*Real.pi,(chebDen (chebH n) (t-θ))⁻¹) := by
      rw [←Finset.mul_sum,chebCell_integral_sum (by omega) hc]
    _≤_ := by
      have h:=mul_le_mul_of_nonneg_left (chebDen_inv_integral hh.1 hh.2 θ) (by norm_num :0≤(10:ℝ))
      exact h.trans_eq (by ring)

private theorem chebCell_quad_error {n:ℕ} (hn:7≤n) (θ:ℝ) (i:Fin (n+n)) :
    |chebH n*chebConj (chebH n) (chebMid n i.val-θ)-
       (∫ t in chebGrid n i.val..chebGrid n (i.val+1),chebConj (chebH n) (t-θ))|≤
      20*chebH n*(∫ t in chebGrid n i.val..chebGrid n (i.val+1),
        (chebDen (chebH n) (t-θ))⁻¹) := by
  have hh:=chebH_small hn
  have hh1 : chebH n≤1 := by linarith [hh.2]
  let a:=chebGrid n i.val
  let b:=chebGrid n (i.val+1)
  have hab:a≤b:=chebGrid_mono (by omega) (Nat.le_succ _)
  let f:=fun t=>chebConj (chebH n) (t-θ)
  have hf:Continuous f:=(chebConj_continuous hh.1 hh1).comp (continuous_id.sub continuous_const)
  let g:=fun t=>(chebDen (chebH n) (t-θ))⁻¹
  have hg:Continuous g:=((chebDen_continuous _).comp (continuous_id.sub continuous_const)).inv₀
    (fun t=>(chebDen_pos hh.1 hh1 _).ne')
  have he : chebH n*f (chebMid n i.val) = ∫ _t in a..b,f (chebMid n i.val) := by
    rw [intervalIntegral.integral_const,show b-a=chebH n by dsimp [a,b]; rw [chebGrid_succ]; ring,smul_eq_mul]
  change |chebH n*f (chebMid n i.val)-(∫ t in a..b,f t)|≤20*chebH n*(∫ t in a..b,g t)
  rw [he,←intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab ((continuous_const.sub hf).abs.intervalIntegrable _ _)
    ((continuous_const.mul hg).intervalIntegrable _ _)
  intro t ht
  have hdist : |(chebMid n i.val-θ)-(t-θ)|≤chebH n := by
    rw [sub_sub_sub_cancel_right,abs_sub_comm]
    exact chebCell_mid_dist (by omega) ht
  have h:=chebConj_local_lip hh.1 hh1 hdist
  dsimp [f,g]
  calc
    _≤20/chebDen (chebH n) (t-θ)*|(chebMid n i.val-θ)-(t-θ)| :=h
    _≤_:=by
      rw [div_eq_mul_inv]
      have he:=mul_le_mul_of_nonneg_left hdist (mul_nonneg (by norm_num :0≤(20:ℝ)) (inv_nonneg.mpr (chebDen_pos hh.1 hh1 (t-θ)).le))
      exact he.trans_eq (by ring)

/-- Uniform row quadrature, retaining the true oscillating cosine factor. -/
theorem cheb_upper_comparison {n:ℕ} (hn:7≤n) (p:ℝ[X]) (hp:admissibleTail (chebRow n) p)
    (θ:ℝ) :
    |p.eval (Real.cos θ)|≤|Real.cos ((n:ℝ)*θ)| *|chebV n (chebReflectData p) θ|+(20*Real.pi+20) := by
  have hn0 : 0<n:=by omega
  have hnR:(0:ℝ)<n:=by exact_mod_cast hn0
  have hh:=chebH_small hn
  have hh1 : chebH n≤1:=by linarith [hh.2]
  let q : Fin (n+n)→ℝ := chebReflectData p
  let h:=chebH n
  let c:=Real.cos ((n:ℝ)*θ)
  have hq : ∀i,|q i|≤1:=chebReflectData_abs hp
  by_cases he : ∃i:Fin n,Real.cos θ=node (chebRow n) i
  · obtain ⟨i,hi⟩:=he
    rw [hi]
    have hp' := hp.2 i
    nlinarith [abs_nonneg c,abs_nonneg (chebV n q θ),Real.pi_pos]
  have hnone : ∀i:Fin n,Real.cos θ≠node (chebRow n) i:=fun i hi=>he ⟨i,hi⟩
  let cotSum:=∑ i:Fin (n+n),q i*tailCot (chebMid n i.val-θ)
  let smoothSum:=∑ i:Fin (n+n),q i*chebConj h (chebMid n i.val-θ)
  let integralSum:=∑ i:Fin (n+n),q i*(∫ t in chebGrid n i.val..chebGrid n (i.val+1),chebConj h (t-θ))
  have hcoef : (2*(n:ℝ))⁻¹=h*(2*Real.pi)⁻¹ := by dsimp [h,chebH]; field_simp [hnR.ne',Real.pi_ne_zero] <;> ring
  have hQ : p.eval (Real.cos θ)=c*(h*(2*Real.pi)⁻¹*cotSum) := by
    rw [chebSigned_full_formula hn0 p hp.1 θ hnone,hcoef]
  have hv : chebV n q θ=-(2*Real.pi)⁻¹*integralSum := by
    have hcont:Continuous (fun t:ℝ=>chebConj (chebH n) (t-θ)):=
      (chebConj_continuous hh.1 hh1).comp (continuous_id.sub continuous_const)
    rw [chebV_integral hn q hq,chebStep_integral_sum hn0 q hcont]
  have hcot : |c*(h*(cotSum-smoothSum))|≤40*Real.pi^2 := by
    have hpoint (i:Fin (n+n)) : |c*(q i*(tailCot (chebMid n i.val-θ)-chebConj h (chebMid n i.val-θ)))|≤
        2*(n:ℝ)*h*(h/(chebDen h (chebMid n i.val-θ))) := by
      rw [chebConj_minus_cot hh.1 hh1,show c*(q i*(tailCot (chebMid n i.val-θ)*h^2/chebDen h (chebMid n i.val-θ)))=
        q i*(c*tailCot (chebMid n i.val-θ))*(h^2/chebDen h (chebMid n i.val-θ)) by ring,abs_mul,abs_mul,
        abs_of_nonneg (div_nonneg (sq_nonneg h) (chebDen_pos hh.1 hh1 _).le)]
      have ha:=mul_le_mul (hq i) (chebCot_cancel hn0 i.val θ) (abs_nonneg _) zero_le_one
      have hb:=mul_le_mul_of_nonneg_right ha (div_nonneg (sq_nonneg h) (chebDen_pos hh.1 hh1 (chebMid n i.val-θ)).le)
      exact hb.trans_eq (by ring)
    have hs : |c*(cotSum-smoothSum)|≤∑ i:Fin (n+n),2*(n:ℝ)*h*(h/chebDen h (chebMid n i.val-θ)) := by
      dsimp [cotSum,smoothSum]
      rw [←Finset.sum_sub_distrib,Finset.mul_sum]
      simp_rw [←mul_sub]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>hpoint i)
    rw [←Finset.mul_sum] at hs
    have hsum:=chebCell_inv_sum hn θ
    have hprod : (n:ℝ)*h=Real.pi := by dsimp [h,chebH]; field_simp [hnR.ne']
    rw [show c*(h*(cotSum-smoothSum))=h*(c*(cotSum-smoothSum)) by ring,abs_mul,abs_of_pos hh.1]
    apply (mul_le_mul_of_nonneg_left hs hh.1.le).trans
    have hz:=mul_le_mul_of_nonneg_left hsum (mul_nonneg (mul_nonneg (by norm_num :0≤(2:ℝ)) hnR.le) hh.1.le)
    have hz' := mul_le_mul_of_nonneg_left hz hh.1.le
    calc
      _≤h*(2*(n:ℝ)*h*(20*Real.pi/h)) :=hz'
      _=40*Real.pi^2 := by field_simp [show h≠0 from hh.1.ne'] <;> nlinarith [congrArg (fun z:ℝ=>Real.pi*z) hprod]
  have hquad : |h*smoothSum-integralSum|≤40*Real.pi := by
    have hpoint (i:Fin (n+n)) :
        |q i*(h*chebConj h (chebMid n i.val-θ)-
          (∫ t in chebGrid n i.val..chebGrid n (i.val+1),chebConj h (t-θ)))|≤
        20*h*(∫ t in chebGrid n i.val..chebGrid n (i.val+1),(chebDen h (t-θ))⁻¹) := by
      rw [abs_mul]
      have he := mul_le_mul_of_nonneg_right (hq i) (abs_nonneg (h*chebConj h (chebMid n i.val-θ)-
        (∫ t in chebGrid n i.val..chebGrid n (i.val+1),chebConj h (t-θ))))
      rw [one_mul] at he
      exact he.trans (chebCell_quad_error hn θ i)
    have hg:Continuous (fun t=>(chebDen h (t-θ))⁻¹):=
      ((chebDen_continuous _).comp (continuous_id.sub continuous_const)).inv₀ (fun t=>(chebDen_pos hh.1 hh1 _).ne')
    calc
      _≤∑ i:Fin (n+n),20*h*(∫ t in chebGrid n i.val..chebGrid n (i.val+1),(chebDen h (t-θ))⁻¹) := by
        dsimp [smoothSum,integralSum]
        rw [Finset.mul_sum,←Finset.sum_sub_distrib]
        simp_rw [show ∀ a b d:ℝ,h*(a*b)-a*d=a*(h*b-d) by intros; ring]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>hpoint i)
      _=20*h*(∫ t in 0..2*Real.pi,(chebDen h (t-θ))⁻¹) := by rw [←Finset.mul_sum,chebCell_integral_sum hn0 hg]
      _≤_ := by
        have he:=mul_le_mul_of_nonneg_left (chebDen_inv_integral hh.1 hh.2 θ) (mul_nonneg (by norm_num :0≤(20:ℝ)) hh.1.le)
        have he' : 20*h*(2*Real.pi/h)=40*Real.pi := by field_simp [show h≠0 from hh.1.ne'] <;> ring
        exact he.trans_eq he'
  have hcerr : |c*(h*cotSum-integralSum)|≤40*Real.pi^2+40*Real.pi := by
    have he : c*(h*cotSum-integralSum)=c*(h*(cotSum-smoothSum))+c*(h*smoothSum-integralSum):=by ring
    rw [he]
    apply (abs_add_le _ _).trans
    have h2 : |c*(h*smoothSum-integralSum)|≤40*Real.pi := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans (by simpa using hquad)
    exact add_le_add hcot h2
  have hsum : |p.eval (Real.cos θ)+c*chebV n q θ|≤20*Real.pi+20 := by
    rw [hQ,hv,show c*(h*(2*Real.pi)⁻¹*cotSum)+c*(-(2*Real.pi)⁻¹*integralSum)=
      (2*Real.pi)⁻¹*(c*(h*cotSum-integralSum)) by ring,abs_mul,abs_of_nonneg (by positivity :0≤(2*Real.pi)⁻¹)]
    apply (mul_le_mul_of_nonneg_left hcerr (by positivity :0≤(2*Real.pi)⁻¹)).trans
    field_simp [Real.pi_ne_zero] <;> ring <;> norm_num
  calc
    _=|(p.eval (Real.cos θ)+c*chebV n q θ)-c*chebV n q θ| := by ring_nf
    _≤|p.eval (Real.cos θ)+c*chebV n q θ|+|c*chebV n q θ| := abs_sub _ _
    _≤_ := by rw [abs_mul]; linarith

/-- Local oscillation of the smoothed conjugate field on any h-cell. -/
theorem chebV_local_variation {n:ℕ} (hn:7≤n) (q:Fin (n+n)→ℝ) (hq:∀i,|q i|≤1)
    {θ φ:ℝ} (hnear:|θ-φ|≤chebH n) : |chebV n q θ-chebV n q φ|≤20 := by
  have hh:=chebH_small hn
  have hh1:chebH n≤1:=by linarith [hh.2]
  let h:=chebH n
  let f:=fun t=>chebStep n q t*chebConj h (t-θ)
  let g:=fun t=>chebStep n q t*chebConj h (t-φ)
  have hf:IntervalIntegrable f volume 0 (2*Real.pi):=
    chebStep_mul_integrable (by omega) q ((chebConj_continuous hh.1 hh1).comp (continuous_id.sub continuous_const))
  have hg:IntervalIntegrable g volume 0 (2*Real.pi):=
    chebStep_mul_integrable (by omega) q ((chebConj_continuous hh.1 hh1).comp (continuous_id.sub continuous_const))
  have hc:Continuous (fun t=>(chebDen h (t-φ))⁻¹):=
    ((chebDen_continuous _).comp (continuous_id.sub continuous_const)).inv₀ (fun t=>(chebDen_pos hh.1 hh1 _).ne')
  have hb : (∫ t in 0..2*Real.pi,|f t-g t|)≤20*h*(∫ t in 0..2*Real.pi,(chebDen h (t-φ))⁻¹) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by positivity) (hf.sub hg).abs ((continuous_const.mul hc).intervalIntegrable _ _)
    intro t _
    dsimp [f,g]
    rw [←mul_sub,abs_mul]
    have he:=mul_le_mul_of_nonneg_right (chebStep_abs (by omega) q hq t) (abs_nonneg (chebConj h (t-θ)-chebConj h (t-φ)))
    rw [one_mul] at he
    apply he.trans
    have hdist : |(t-θ)-(t-φ)|≤h := by rw [show t-θ-(t-φ)=φ-θ by ring,abs_sub_comm]; exact hnear
    exact (chebConj_local_lip hh.1 hh1 hdist).trans (by
      rw [div_eq_mul_inv]
      have he:=mul_le_mul_of_nonneg_left hdist (mul_nonneg (by norm_num :0≤(20:ℝ)) (inv_nonneg.mpr (chebDen_pos hh.1 hh1 (t-φ)).le))
      exact he.trans_eq (by ring))
  rw [chebV_integral hn q hq,chebV_integral hn q hq]
  change |-(2*Real.pi)⁻¹*(∫ t in 0..2*Real.pi,f t)-(-(2*Real.pi)⁻¹*(∫ t in 0..2*Real.pi,g t))|≤20
  rw [←mul_sub,abs_mul,abs_neg,abs_of_nonneg (by positivity :0≤(2*Real.pi)⁻¹),←intervalIntegral.integral_sub hf hg]
  apply (mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans hb)
    (by positivity)).trans
  have he:=mul_le_mul_of_nonneg_left (chebDen_inv_integral hh.1 hh.2 φ) (mul_nonneg (by norm_num :0≤(20:ℝ)) hh.1.le)
  have hcalc : (2*Real.pi)⁻¹*(20*h*(2*Real.pi/h))=20 := by
    field_simp [Real.pi_ne_zero,show h≠0 from hh.1.ne'] <;> ring
  calc
    _≤(2*Real.pi)⁻¹*(20*h*(2*Real.pi/h)):=mul_le_mul_of_nonneg_left he (by positivity)
    _=20:=hcalc

end Erdos1968Tail
