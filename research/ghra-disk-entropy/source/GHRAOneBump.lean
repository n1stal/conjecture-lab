module
public import GHRAOneBumpRange
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical ENNReal Topology
namespace GHRAOne
variable {K : Set ℂ} {μ : Measure K}

/-- An atomless probability on the compact metric subtype has measurable sets
    of arbitrarily small strictly positive mass. -/
theorem small_positive_set [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (e : ℝ) (he : 0<e) :
    ∃ A : Set K, MeasurableSet A ∧ 0<μ.real A ∧ μ.real A<e := by
  have hμne : μ ≠ 0 := by
    intro hzero
    have h := measure_univ (μ:=μ)
    rw [hzero] at h
    simp at h
  obtain ⟨x,hx⟩:=Measure.nonempty_support (μ:=μ) hμne
  let U : ℕ→Set K := fun n=>Metric.ball x (1/((n:ℝ)+1))
  have hU : ∀ n, MeasurableSet (U n) := fun _=>Metric.isOpen_ball.measurableSet
  have hUA : Antitone U := by
    intro a b hab
    apply Metric.ball_subset_ball
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
  have hInter : (⋂ n,U n)={x} := by
    ext y
    constructor
    · intro hy
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hd:0<dist y x := dist_pos.mpr hne
      obtain ⟨n,hn⟩:=exists_nat_gt (1/dist y x)
      have hy' := Metric.mem_ball.mp (Set.mem_iInter.mp hy n)
      change dist y x < 1/((n:ℝ)+1) at hy'
      have h1 := (lt_div_iff₀ (show 0<(n:ℝ)+1 by positivity)).mp hy'
      have h2 := (div_lt_iff₀ hd).mp hn
      nlinarith
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      apply Set.mem_iInter.mpr
      intro n
      exact Metric.mem_ball_self (by positivity)
  have hInf : (⨅ n,μ (U n))=0 := by
    rw [←hUA.measure_iInter (fun n=>(hU n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩,
      hInter,measure_singleton]
  have hsmall : ∃ n, μ (U n)<ENNReal.ofReal e := by
    by_contra! hn
    have h := le_iInf hn
    rw [hInf] at h
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr he)) h
  obtain ⟨n,hn⟩:=hsmall
  have hpos : 0<μ (U n) :=
    (Measure.mem_support_iff_forall x).1 hx _ (Metric.ball_mem_nhds _ (by positivity))
  refine ⟨U n,hU n, ?_,?_⟩
  · exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  · have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hn
    simpa [measureReal_def,ENNReal.toReal_ofReal he.le] using hh

private def bumpTarget (μ : Measure K) (A : Set K) (x : K) : ℝ :=
  1-(μ.real A)⁻¹*A.indicator (fun _ : K=>(1:ℝ)) x

private theorem bumpTarget_bd {A : Set K} (hA : MeasurableSet A) :
    BoundedDens (bumpTarget μ A) := by
  refine ⟨measurable_const.sub (measurable_const.mul (measurable_const.indicator hA)),
    1+|(μ.real A)⁻¹|,by positivity,?_⟩
  intro x
  unfold bumpTarget
  by_cases hx:x∈A
  · rw [Set.indicator_of_mem hx,mul_one]
    simpa using abs_sub (1:ℝ) ((μ.real A)⁻¹)
  · simp [hx,abs_nonneg]

private theorem bumpTarget_mean [IsProbabilityMeasure μ] {A : Set K}
    (hA : MeasurableSet A) (hpos : 0<μ.real A) :
    (∫ x,bumpTarget μ A x ∂μ)=0 := by
  unfold bumpTarget
  rw [integral_sub (integrable_const _) (((integrable_const (1:ℝ)).indicator hA).const_mul _),
    integral_const_mul,integral_indicator hA]
  simp [hpos.ne']

/-- Approximate the mean-zero bump which equals one outside a tiny measurable set.
    A genuine L² estimate and Markov produce a large positive-potential set. -/
theorem equilibrium_density_bump [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hK : IsCompact K) (hr : LogRows μ) (hU : ∀ᵐ x ∂μ, logPotential μ x=0)
    (e : ℝ) (he : 0<e) :
    ∃ f : K→ℝ, BoundedDens f ∧ (∫ x,f x ∂μ)=0 ∧
      ∃ G : Set K, MeasurableSet G ∧ 1-2*e<μ.real G ∧
        ∀ x∈G, 1/2 ≤ densityPotential μ f x := by
  obtain ⟨A,hA,ha,hae⟩:=small_positive_set (μ:=μ) e he
  let ψ:=bumpTarget μ A
  have hb : BoundedDens ψ:=bumpTarget_bd hA
  obtain ⟨f,hf,hfm,happ⟩:=densityPotential_approx hK hr hU ψ
    (boundedDens_memLp hb) (bumpTarget_mean hA ha) (e/4) (by positivity)
  let err:=fun x=> (densityPotential μ f x-ψ x)^2
  have herr : Integrable err μ :=
    ((densityPotential_memLp hr hf).sub (boundedDens_memLp hb)).integrable_sq
  let B : Set K := {x | (1/4:ℝ) ≤ err x}
  have hB : MeasurableSet B := measurableSet_le measurable_const
    (((densityPotential_measurable (μ:=μ) hf.1).sub hb.1).pow_const (2:ℕ))
  have hBc : μ.real B < e := by
    have hm := mul_meas_ge_le_integral_of_nonneg
      (μ:=μ) (f:=err) (Eventually.of_forall fun x=>sq_nonneg _) herr (1/4)
    change (1/4:ℝ)*μ.real B ≤ ∫ x,err x ∂μ at hm
    change (∫ x,err x ∂μ)<e/4 at happ
    linarith
  let G := (A∪B)ᶜ
  have hG : MeasurableSet G := (hA.union hB).compl
  refine ⟨f,hf,hfm,G,hG,?_,?_⟩
  · have hsum:=measureReal_union_le (μ:=μ) A B
    have hc := measureReal_compl (μ:=μ) (hA.union hB)
    change μ.real G = μ.real Set.univ - μ.real (A∪B) at hc
    rw [probReal_univ] at hc
    linarith
  · intro x hx
    have hxA : x∉A := fun h=>hx (Or.inl h)
    have hxB : x∉B := fun h=>hx (Or.inr h)
    have hψ : ψ x=1 := by simp [ψ,bumpTarget,hxA]
    have hsq : (densityPotential μ f x-1)^2 < 1/4 := by
      have hh : err x < 1/4 := lt_of_not_ge hxB
      simpa [err,hψ] using hh
    by_contra! hn
    nlinarith

/-- The exact capacity-one equilibrium perturbation to a probability law with
    positive ordinary logarithmic potential at arbitrary near-full mass. -/
theorem equilibrium_positiveLaw (hK : IsCompact K) (hEq : Equilibrium μ)
    (hε : 0<ε) : ∃ σ : Measure K, PositiveLaw σ ε := by
  letI : IsProbabilityMeasure μ := hEq.1
  letI : NullSingletonClass μ := hEq.2.1
  have hr := hEq.2.2.1
  have hU := hEq.2.2.2
  let e : ℝ := (min ε 1)/8
  have he : 0<e := div_pos (lt_min hε (by norm_num)) (by norm_num)
  have he1 : e≤1/8 := by dsimp [e]; linarith [min_le_right ε (1:ℝ)]
  have heε : e≤ε/8 := by dsimp [e]; linarith [min_le_left ε (1:ℝ)]
  obtain ⟨f,hf,hfm,G,hG,hGmass,hGpot⟩:=equilibrium_density_bump hK hr hU e he
  obtain ⟨hfmbl,C,hC,hfb⟩:=hf
  let t:= e/(C+1)
  have ht : 0<t := div_pos he (by linarith)
  have htf (x : K) : |t*f x| ≤ e := by
    rw [abs_mul,abs_of_pos ht]
    calc
      t*|f x| ≤ t*C := mul_le_mul_of_nonneg_left (hfb x) ht.le
      _ = e*C/(C+1) := by dsimp [t]; ring
      _ ≤ e := (div_le_iff₀ (by linarith : 0<C+1)).2 (by nlinarith)
  let w:=fun x:K=>1+t*f x
  have hwlow (x:K) : 1-e≤w x := by
    have h:= (abs_le.mp (htf x)).1
    dsimp [w]; linarith
  have hwup (x:K) : w x≤1+e := by
    have h:= (abs_le.mp (htf x)).2
    dsimp [w]; linarith
  have hwpos (x:K) : 0≤w x := by linarith [hwlow x]
  have hwm : Measurable w := measurable_const.add (measurable_const.mul hfmbl)
  have hfi : Integrable f μ := (boundedDens_memLp (μ:=μ) ⟨hfmbl,C,hC,hfb⟩).integrable (by norm_num)
  have hwi : Integrable w μ := (integrable_const (1:ℝ)).add (hfi.const_mul t)
  have hwmean : (∫ x,w x ∂μ)=1 := by
    dsimp [w]
    rw [integral_add (integrable_const _) (hfi.const_mul _),integral_const_mul,hfm,mul_zero,add_zero]
    simp
  let d:=fun x:K=>ENNReal.ofReal (w x)
  let σ:=μ.withDensity d
  have hd : Measurable d := hwm.ennreal_ofReal
  have hdtop : ∀ᵐ x ∂μ,d x<∞ := Eventually.of_forall fun x=>ENNReal.ofReal_lt_top
  have hdt (x:K) : (d x).toReal=w x := ENNReal.toReal_ofReal (hwpos x)
  have hσprob : IsProbabilityMeasure σ := by
    constructor
    dsimp [σ]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (w x) ∂μ)=1
    rw [←ofReal_integral_eq_lintegral_ofReal hwi (Eventually.of_forall hwpos),hwmean,ENNReal.ofReal_one]
  letI : IsProbabilityMeasure σ := hσprob
  have hσsing : NullSingletonClass σ := by dsimp [σ]; infer_instance
  have hac : σ ≪ μ := withDensity_absolutelyContinuous _ _
  have hσrows : ∀ᵐ x ∂σ, Integrable (logKernel x) σ := by
    obtain ⟨B,hB,hrow⟩:=hr
    filter_upwards [hac.ae_le hrow] with x hx
    apply (integrable_withDensity_iff hd hdtop).2
    have hInt : Integrable (fun y=>logKernel x y*w y) μ :=
      hx.1.mul_bdd (c:=1+e) hwm.aestronglyMeasurable
        (Eventually.of_forall fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (hwpos y)]; exact hwup y)
    simpa only [hdt] using hInt
  have hpot : ∀ᵐ x ∂σ, logPotential σ x = t*densityPotential μ f x := by
    obtain ⟨B,hB,hrow⟩:=hr
    filter_upwards [hac.ae_le hrow,hac.ae_le hU] with x hx h0
    unfold logPotential
    change (∫ y, logKernel x y ∂μ.withDensity d)=_
    rw [integral_withDensity_eq_integral_toReal_smul hd hdtop]
    have hInt:=densityPotential_row_integrable (μ:=μ) ⟨hfmbl,C,hC,hfb⟩ hx.1
    have heq : (fun y=> (d y).toReal • logKernel x y) =
        fun y=>logKernel x y+t*(logKernel x y*f y) := by
      funext y
      rw [hdt,smul_eq_mul]
      dsimp [w]
      ring
    rw [heq,integral_add hx.1 (hInt.const_mul t),integral_const_mul]
    change logPotential μ x + t*densityPotential μ f x=_
    rw [h0,zero_add]
  have hGr : σ.real G = ∫ x in G,w x ∂μ := by
    change (μ.withDensity d).real G=_
    rw [withDensity_real_apply_eq_integral hd.aemeasurable (hdtop.mono fun _ hx _=>hx)
      hG.nullMeasurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall hdt
  have hlower : (1-e)*μ.real G≤σ.real G := by
    rw [hGr]
    calc
      _ = ∫ _x in G,(1-e) ∂μ := by simp [mul_comm]
      _ ≤ _ := integral_mono (integrable_const _) hwi.integrableOn hwlow
  have hmass : 1-ε < σ.real G := by
    have hstrict:=mul_lt_mul_of_pos_left hGmass (by linarith : 0<1-e)
    nlinarith [sq_nonneg e]
  refine ⟨σ,hσprob,hσsing,hσrows,t/2,by positivity,?_⟩
  have hsub : G ≤ᵐ[σ] {x:K | t/2≤logPotential σ x} := by
    filter_upwards [hpot] with x hx hGx
    change t/2≤logPotential σ x
    rw [hx]
    exact (show t/2=t*(1/2) by ring).le.trans
      (mul_le_mul_of_nonneg_left (hGpot x hGx) ht.le)
  exact hmass.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub))

#print axioms equilibrium_positiveLaw
end GHRAOne
