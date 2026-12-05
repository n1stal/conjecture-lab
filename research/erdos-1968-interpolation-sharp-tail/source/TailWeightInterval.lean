module
public import TailWeightAverage
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
namespace Erdos1968Tail
open Set Filter MeasureTheory Finset
open scoped Classical BigOperators ENNReal Topology

theorem intervalIndicator_nonneg (s:Set ℝ)(x:ℝ) : 0≤ intervalIndicator s x := by
  by_cases hx:x∈s <;> simp [intervalIndicator,hx]

theorem intervalIndicator_le_one (s:Set ℝ)(x:ℝ) : intervalIndicator s x≤1 := by
  by_cases hx:x∈s <;> simp [intervalIndicator,hx]

theorem intervalIndicator_integrable_Icc (l u:ℝ) : Integrable (intervalIndicator (Icc l u)) := by
  unfold intervalIndicator
  apply IntegrableOn.integrable_indicator _ measurableSet_Icc
  exact continuous_const.integrableOn_Icc

theorem integral_intervalIndicator_Icc {l u:ℝ}(hlu:l≤u) :
    (∫ x,intervalIndicator (Icc l u) x)=u-l := by
  rw [intervalIndicator,integral_indicator measurableSet_Icc,integral_const,
    measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlu),smul_eq_mul,mul_one]

theorem innerConv_intervalIndicator_upper {k:ℝ→ℝ}(hk:TailKernelFacts k){l u:ℝ}(hlu:l≤u) :
    innerConv k (intervalIndicator (Icc l u)) (intervalIndicator (Icc l u))≤u-l := by
  rw [←integral_intervalIndicator_Icc hlu]
  apply integral_mono (innerConv_integrable hk (intervalIndicator_integrable_Icc l u)
    (intervalIndicator_integrable_Icc l u)) (intervalIndicator_integrable_Icc l u)
  intro x
  have h:=conv_one_bound hk (intervalIndicator_integrable_Icc l u)
    (intervalIndicator_nonneg _) (intervalIndicator_le_one _) x
  simpa using mul_le_mul_of_nonneg_right h (intervalIndicator_nonneg _ x)

theorem poisson_large_interval_lower {a:ℝ}(ha:0<a)(ha1:a≤1){x:ℝ}(hx:x∈Icc (-1:ℝ) 1) :
    1/4≤conv (poissonKernel a) (intervalIndicator (Icc (-1:ℝ) 1)) x := by
  have he : conv (poissonKernel a) (intervalIndicator (Icc (-1:ℝ) 1)) x =
      ∫ y in Icc (-1:ℝ) 1,poissonKernel a (x-y) := by
    unfold conv intervalIndicator
    have h : (fun y:ℝ=>poissonKernel a (x-y)*((Icc (-1:ℝ) 1).indicator (fun _=>1) y))=
        (Icc (-1:ℝ) 1).indicator (fun y=>poissonKernel a (x-y)) := by
      funext y
      by_cases hy:y∈Icc (-1:ℝ) 1 <;> simp [hy]
    rw [h,integral_indicator measurableSet_Icc]
  rw [he]
  have hrev : ∀y:ℝ,poissonKernel a (x-y)=poissonKernel a (y-x) :=
    fun y=>by rw [←pk_even a (y-x),neg_sub]
  simp_rw [hrev]
  by_cases h:x≤0
  · have hsub : Icc x (x+1)⊆Icc (-1:ℝ) 1:=fun y hy=>⟨hx.1.trans hy.1,by linarith [hy.2]⟩
    have hm := setIntegral_mono_set (show IntegrableOn (fun y=>poissonKernel a (y-x)) (Icc (-1:ℝ) 1) from
      ((pk_continuous ha).comp (continuous_id.sub continuous_const)).integrableOn_Icc)
      (Eventually.of_forall fun y=>pk_nonneg ha _) (Eventually.of_forall hsub)
    have hI := poisson_interval_integral a x x (x+1) ha (by linarith)
    rw [sub_self,zero_div,Real.arctan_zero,sub_zero,show x+1-x=1 by ring] at hI
    have h0 := poisson_mass_zero_one ha ha1
    rw [integral_poisson_Icc ha zero_le_one,zero_div,Real.arctan_zero,sub_zero] at h0
    linarith
  · have hsub : Icc (x-1) x⊆Icc (-1:ℝ) 1:=fun y hy=>⟨by linarith [hy.1],hy.2.trans hx.2⟩
    have hm := setIntegral_mono_set (show IntegrableOn (fun y=>poissonKernel a (y-x)) (Icc (-1:ℝ) 1) from
      ((pk_continuous ha).comp (continuous_id.sub continuous_const)).integrableOn_Icc)
      (Eventually.of_forall fun y=>pk_nonneg ha _) (Eventually.of_forall hsub)
    have hI := poisson_interval_integral a x (x-1) x ha (by linarith)
    rw [sub_self,zero_div,Real.arctan_zero,show x-1-x= -1 by ring,neg_div,Real.arctan_neg,zero_sub,neg_neg] at hI
    have h0 := poisson_mass_zero_one ha ha1
    rw [integral_poisson_Icc ha zero_le_one,zero_div,Real.arctan_zero,sub_zero] at h0
    linarith

theorem scaleK_large_interval_lower {Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j){x:ℝ}(hx:x∈Icc (-1:ℝ) 1) :
    1/4≤conv (scaleKernel Δ j 0) (intervalIndicator (Icc (-1:ℝ) 1)) x := by
  rw [scaleK_conv_sum hΔ hj (scaleEta_pos _ _) (intervalIndicator_integrable_Icc _ _)]
  have h := sum_le_sum (s:=range j) (fun k hk=>poisson_large_interval_lower
    (scaleK_height_pos hΔ (mem_range.mp hk) (scaleEta_pos Δ j))
    (by simpa using scaleEta_le_one hΔ.le (k+1)) hx)
  have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg j : (0:ℝ)≤j))
  have hjr : (j:ℝ)≠0:=by exact_mod_cast hj.ne'
  simpa [Finset.sum_const, nsmul_eq_mul, hjr, mul_assoc] using h'

/-- Exact length of the overlap of the central interval and its translate. -/
private theorem central_overlap (t:ℝ) :
    (∫ x in centralInterval,intervalIndicator centralInterval (x-t))=max 0 (1-|t|) := by
  let C:=centralInterval
  have hC:MeasurableSet C:=measurableSet_Icc
  let D : Set ℝ := Icc (max (-(1/2:ℝ)) (t-1/2)) (min (1/2) (t+1/2))
  have he : C∩((fun x:ℝ=>x-t)⁻¹' C)=D := by
    ext x
    change ((-(1/2:ℝ) ≤ x ∧ x ≤ 1/2) ∧ (-(1/2:ℝ) ≤ x-t ∧ x-t ≤ 1/2)) ↔
      max (-(1/2:ℝ)) (t-1/2) ≤ x ∧ x ≤ min (1/2) (t+1/2)
    rw [max_le_iff,le_min_iff]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3,h4⟩
      exact ⟨⟨h1,by linarith⟩,h2,by linarith⟩
    · rintro ⟨⟨h1,h2⟩,h3,h4⟩
      exact ⟨⟨h1,h3⟩,by linarith,by linarith⟩
  have hfun : (fun x=>intervalIndicator C (x-t))= ((fun x:ℝ=>x-t)⁻¹' C).indicator (fun _=>1) := by
    funext x
    by_cases hx:x-t∈C <;> simp [intervalIndicator,hx]
  change (∫ x in C,intervalIndicator C (x-t))=_
  rw [hfun,integral_indicator (hC.preimage (by fun_prop)),integral_const,
    measureReal_def,Measure.restrict_restrict (hC.preimage (by fun_prop)),Measure.restrict_apply_univ,
    Set.inter_comm,he]
  simp only [smul_eq_mul,mul_one,D,Real.volume_Icc,ENNReal.toReal_ofReal']
  rw [max_comm (min _ _ - max _ _) 0]
  by_cases ht:0≤t
  · rw [abs_of_nonneg ht,max_eq_right (by linarith : -(1/2:ℝ)≤t-1/2),
      min_eq_left (by linarith : (1/2:ℝ)≤t+1/2)]
    congr 1 <;> ring
  · have ht':t≤0:=le_of_not_ge ht
    rw [abs_of_nonpos ht',max_eq_left (by linarith : t-1/2≤ -(1/2:ℝ)),
      min_eq_right (by linarith : t+1/2≤(1/2:ℝ))]
    congr 1 <;> ring

theorem central_kernel_loss {k:ℝ→ℝ}(hk:TailKernelFacts k) :
    1-innerConv k (intervalIndicator centralInterval) (intervalIndicator centralInterval)=
      ∫ t,min 1 |t| * k t := by
  let g:=intervalIndicator centralInterval
  have hg:Integrable g:=intervalIndicator_integrable_Icc _ _
  have hmg : Measurable g := measurable_const.indicator measurableSet_Icc
  let H : ℝ×ℝ→ℝ:=fun p=>g p.1*(k p.2*g (p.1-p.2))
  have hi : Integrable H ((volume:Measure ℝ).prod volume) := by
    have hb := hg.mul_prod hk.integrable
    apply Integrable.mono' hb
    · exact (hmg.comp measurable_fst).aestronglyMeasurable.mul
        ((hk.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
          (hmg.comp (by fun_prop)).aestronglyMeasurable)
    · exact Eventually.of_forall fun p=>by
        simp only [H,Real.norm_eq_abs]
        rw [abs_of_nonneg (mul_nonneg (intervalIndicator_nonneg _ _)
          (mul_nonneg (hk.nonneg _) (intervalIndicator_nonneg _ _)))]
        have h := mul_le_mul_of_nonneg_left (intervalIndicator_le_one centralInterval (p.1-p.2)) (hk.nonneg p.2)
        simpa using mul_le_mul_of_nonneg_left h (intervalIndicator_nonneg centralInterval p.1)
  have hc : innerConv k g g=∫ t,k t*max 0 (1-|t|) := by
    unfold innerConv
    calc
      _ = ∫ x,∫ t,H (x,t) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x=>by
          have he : conv k g x=∫ t,k t*g (x-t) := by
            unfold conv
            rw [←integral_sub_left_eq_self (fun y:ℝ=>k (x-y)*g y) volume x]
            simp only [sub_sub_self]
          change conv k g x*g x=∫ t,H (x,t)
          rw [he,mul_comm (∫ t,k t*g (x-t)) (g x),←integral_const_mul]
      _ = ∫ t,∫ x,H (x,t) := integral_integral_swap hi
      _ = _ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t=>by
          have he : (fun x:ℝ=>H (x,t))=fun x=>k t*(centralInterval.indicator (fun x=>g (x-t)) x) := by
            funext x
            by_cases hx:x∈centralInterval <;> simp [H,g,intervalIndicator,hx] <;> ring
          change (∫ x,H (x,t))=k t*max 0 (1-|t|)
          rw [he,integral_const_mul,integral_indicator (show MeasurableSet centralInterval from measurableSet_Icc)]
          change k t*(∫ x in centralInterval,intervalIndicator centralInterval (x-t))=_
          rw [central_overlap]
  have hF : Integrable (fun t=>k t*max 0 (1-|t|)) := by
    apply hk.integrable.mul_bdd (c:=1) (continuous_const.max (continuous_const.sub continuous_abs)).aestronglyMeasurable
    exact Eventually.of_forall fun t=>by
      change ‖max 0 (1-|t|)‖≤1
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by linarith [abs_nonneg t])
  change 1-innerConv k g g=_
  rw [hc]
  calc
    _ = (∫ t,k t)-(∫ t,k t*max 0 (1-|t|)) := by rw [hk.mass]
    _ = _ := ?_
  rw [←integral_sub hk.integrable hF]
  apply integral_congr_ae
  exact Eventually.of_forall fun t=>by
    change k t-k t*max 0 (1-|t|)=min 1 |t| * k t
    by_cases ht:|t|≤1
    · rw [max_eq_right (sub_nonneg.mpr ht),min_eq_right ht]; ring
    · have h:=le_of_not_ge ht
      rw [max_eq_left (sub_nonpos.mpr h),min_eq_left h]; ring

private theorem geometric_sqrt_sum {Δ:ℝ}(hΔ:0<Δ)(j:ℕ) :
    (∑ k∈range j,Real.sqrt (scaleEta Δ (k+1)))≤2/Δ := by
  let q:=Real.exp (-Δ/2)
  have hq : 0<q:=Real.exp_pos _
  have hq1 : q<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have he (k:ℕ) : Real.sqrt (scaleEta Δ k)=q^k := by
    have hp : 0≤q^k:=pow_nonneg hq.le k
    have hh : scaleEta Δ k=(q^k)^2 := by
      dsimp [scaleEta,scaleL,q]
      rw [←Real.exp_nat_mul,pow_two,←Real.exp_add]
      congr 1
      ring
    rw [hh,Real.sqrt_sq hp]
  have hqE : Real.exp (Δ/2)*q=1 := by
    dsimp [q]
    rw [←Real.exp_add,show Δ/2+(-Δ/2)=0 by ring,Real.exp_zero]
  have htel (k:ℕ) : (Real.exp (Δ/2)-1)*Real.sqrt (scaleEta Δ (k+1))=q^k-q^(k+1) := by
    rw [he,pow_succ]
    calc
      _ = q^k*(Real.exp (Δ/2)*q)-q^k*q := by ring
      _ = _ := by rw [hqE,mul_one]
  have hs (j:ℕ) : (∑ k∈range j,(q^k-q^(k+1)))=1-q^j := by
    induction j with
    | zero=>simp
    | succ j ih=>rw [sum_range_succ,ih]; ring
  have h := calc
    (Real.exp (Δ/2)-1)*(∑ k∈range j,Real.sqrt (scaleEta Δ (k+1))) =
      ∑ k∈range j,(q^k-q^(k+1)) := by rw [Finset.mul_sum]; exact sum_congr rfl fun k _=>htel k
    _ = 1-q^j := hs j
  have hE : Δ/2≤Real.exp (Δ/2)-1:=by linarith [Real.add_one_le_exp (Δ/2)]
  have hS : 0≤∑ k∈range j,Real.sqrt (scaleEta Δ (k+1)):=sum_nonneg fun _ _=>Real.sqrt_nonneg _
  have hM := mul_le_mul_of_nonneg_right hE hS
  have hQ:=pow_nonneg hq.le j
  apply (le_div_iff₀ hΔ).2
  linarith

theorem scaleK_central_loss {Δ:ℝ}(hΔ:0<Δ){j:ℕ}(hj:0<j){h:ℝ}
    (hh:0≤h)(hhη:h<scaleEta Δ j) :
    1-innerConv (scaleKernel Δ j h) (intervalIndicator centralInterval)
        (intervalIndicator centralInterval)≤4/scaleL Δ j := by
  rw [central_kernel_loss (scaleK_facts hΔ hj hhη)]
  have hfun : (fun t:ℝ=>min 1 |t| * scaleKernel Δ j h t)=
      fun t=>(j:ℝ)⁻¹*∑ k∈range j,min 1 |t| * poissonKernel (scaleEta Δ (k+1)-h) t := by
    funext t
    unfold scaleKernel
    calc
      _ = (j:ℝ)⁻¹*(min 1 |t| * ∑ k∈range j,poissonKernel (scaleEta Δ (k+1)-h) t) := by ring
      _ = _ := by rw [Finset.mul_sum]
  rw [hfun,integral_const_mul,integral_finsetSum _]
  · have hsum := sum_le_sum (s:=range j) (fun k hk=>
        (poisson_minabs_bound (scaleK_height_pos hΔ (mem_range.mp hk) hhη)
          (by linarith [scaleEta_le_one hΔ.le (k+1)])).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_self _ hh)) (by norm_num)))
    have hM := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg j : (0:ℝ)≤j))
    rw [←Finset.mul_sum] at hM
    have hS:=mul_le_mul_of_nonneg_left (geometric_sqrt_sum hΔ j) (by norm_num : (0:ℝ)≤2)
    have hS':=(mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr (Nat.cast_nonneg j : (0:ℝ)≤j)))
    apply hM.trans (hS'.trans_eq _)
    unfold scaleL
    have hjr : (j:ℝ)≠0:=by exact_mod_cast hj.ne'
    field_simp [hjr,hΔ.ne'] <;> ring
  · intro k hk
    apply (poisson_integrable (scaleK_height_pos hΔ (mem_range.mp hk) hhη)).bdd_mul (c:=1)
      (continuous_const.min continuous_abs).aestronglyMeasurable
    exact Eventually.of_forall fun t=>by
      change ‖min 1 |t|‖≤1
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (abs_nonneg t))]
      exact min_le_left _ _

end Erdos1968Tail
