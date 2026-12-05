module
public import GHRAAllBumpOrthogonal

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical ENNReal Topology InnerProductSpace
namespace GHRAOne
variable {K : Set ℂ} {μ : Measure K}

/-- A positive measurable set for a point-null probability contains
measurable subsets of arbitrarily small strictly positive mass. -/
private theorem general_small_subset [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {S : Set K} (hS : MeasurableSet S) (hSpos : μ S ≠ 0)
    (e : ℝ) (he : 0<e) :
    ∃ A : Set K, MeasurableSet A ∧ A ⊆ S ∧ 0<μ A ∧ μ.real A<e := by
  have hνne : μ.restrict S ≠ 0 := fun hz => hSpos (Measure.restrict_eq_zero.mp hz)
  obtain ⟨x,hx⟩:=Measure.nonempty_support (μ:=μ.restrict S) hνne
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
  have hpos : 0 < (μ.restrict S) (U n) :=
    (Measure.mem_support_iff_forall x).1 hx _ (Metric.ball_mem_nhds _ (by positivity))
  rw [Measure.restrict_apply (hU n)] at hpos
  refine ⟨U n ∩ S,(hU n).inter hS, inter_subset_right,hpos,?_⟩
  have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2
    ((measure_mono (inter_subset_left : U n ∩ S ⊆ U n)).trans_lt hn)
  simpa [measureReal_def,ENNReal.toReal_ofReal he.le] using hh

private theorem general_small_positive_integral [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : K→ℝ) (hgm : Measurable g) (hgi : Integrable g μ)
    (hg : 0 < ∫ x,g x ∂μ) (e : ℝ) (he : 0<e) :
    ∃ A : Set K, MeasurableSet A ∧ μ.real A<e ∧ 0 < ∫ x in A,g x ∂μ := by
  let S : Set K := {x | 0 < g x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hgm
  have hSpos : μ S ≠ 0 := by
    intro hz
    have hneg : g ≤ᵐ[μ] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
      exact le_of_not_gt hx
    exact (not_lt_of_ge (integral_nonpos_of_ae hneg)) hg
  obtain ⟨A,hA,hAS,hApos,hAe⟩:=general_small_subset hS hSpos e he
  have hpos : 0 ≤ᵐ[μ.restrict A] g := by
    filter_upwards [ae_restrict_mem hA] with x hx
    exact (show 0 < g x from hAS hx).le
  have hsupport : Function.support g ∩ A = A :=
    Set.inter_eq_right.2 (fun x hx => ne_of_gt (show 0 < g x from hAS hx))
  refine ⟨A,hA,hAe,(setIntegral_pos_iff_support_of_nonneg_ae hpos hgi.integrableOn).2 ?_⟩
  rwa [hsupport]

/-- A nonzero mean supplies a tiny measurable set with genuinely nonzero signed integral. -/
theorem general_small_nonzero_integral [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (g : K→ℝ) (hgm : Measurable g) (hgi : Integrable g μ)
    (hg : (∫ x,g x ∂μ)≠0) (e : ℝ) (he : 0<e) :
    ∃ A : Set K, MeasurableSet A ∧ μ.real A<e ∧ (∫ x in A,g x ∂μ)≠0 := by
  rcases lt_or_gt_of_ne hg with hn | hp
  · have hm : 0 < (∫ x,-g x ∂μ) := by rw [integral_neg]; linarith
    obtain ⟨A,hA,hAe,hAp⟩:=general_small_positive_integral (fun x=>-g x)
      hgm.neg hgi.neg hm e he
    refine ⟨A,hA,hAe,?_⟩
    rw [integral_neg] at hAp
    exact (show (∫ x in A,g x ∂μ)<0 by linarith).ne
  · obtain ⟨A,hA,hAe,hAp⟩:=general_small_positive_integral g hgm hgi hp e he
    exact ⟨A,hA,hAe,hAp.ne'⟩

private def generalBumpTarget (A : Set K) (a : ℝ) (x : K) : ℝ :=
  1-a*A.indicator (fun _ : K=>(1:ℝ)) x

private theorem generalBumpTarget_bd {A : Set K} (hA : MeasurableSet A) (a : ℝ) :
    BoundedDens (generalBumpTarget A a) := by
  refine ⟨measurable_const.sub (measurable_const.mul (measurable_const.indicator hA)),
    1+|a|,by positivity,?_⟩
  intro x
  unfold generalBumpTarget
  by_cases hx:x∈A
  · rw [Set.indicator_of_mem hx,mul_one]
    simpa using abs_sub (1:ℝ) a
  · simp [hx,abs_nonneg]

/-- A bounded measurable target equal to one away from arbitrarily small mass,
in the double orthogonal complement of the zero-mean potential range. No
zero-potential or equilibrium assumption is imposed. -/
theorem general_bump_target [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hK : IsCompact K) (hr : LogRows μ) (e : ℝ) (he : 0<e) :
    ∃ (A : Set K) (ψ : K→ℝ) (hψ : MemLp ψ 2 μ),
      MeasurableSet A ∧ μ.real A<e ∧ BoundedDens ψ ∧
      (∀ x∉A,ψ x=1) ∧ hψ.toLp ψ ∈ (densityPotentialSpace μ hr)ᗮᗮ := by
  by_cases hn : ∃ g : Lp ℝ 2 μ, g∈(densityPotentialSpace μ hr)ᗮ ∧ g≠0
  · obtain ⟨g,hg,hgn⟩:=hn
    have hgi : Integrable (g : K→ℝ) μ := (Lp.memLp g).integrable (by norm_num)
    have hgm : Measurable (g : K→ℝ) := (Lp.stronglyMeasurable g).measurable
    have hgmean : (∫ x,g x ∂μ)≠0 := fun hz => hgn
      (general_orthogonal_mean_zero hK hr g hg hz)
    obtain ⟨A,hA,hAe,hAgn⟩:=general_small_nonzero_integral (μ:=μ) g hgm hgi hgmean e he
    let a : ℝ := (∫ x,g x ∂μ)/(∫ x in A,g x ∂μ)
    let ψ := generalBumpTarget A a
    have hb : BoundedDens ψ := generalBumpTarget_bd hA a
    have hψ := boundedDens_memLp (μ:=μ) hb
    have hInd : Integrable (fun x => A.indicator (fun _ : K => (1:ℝ)) x * g x) μ := by
      apply hgi.bdd_mul (c:=1) (measurable_const.indicator hA).aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        by_cases hx:x∈A <;> simp [hx]
    have hI : (∫ x, A.indicator (fun _ : K => (1:ℝ)) x * g x ∂μ) =
        ∫ x in A,g x ∂μ := by
      rw [←integral_indicator hA]
      congr 1
      funext x
      by_cases hx:x∈A <;> simp [hx]
    have hpair : (∫ x,g x * ψ x ∂μ)=0 := by
      have hp : (fun x => g x * ψ x) =
          fun x => g x - a*(A.indicator (fun _ : K => (1:ℝ)) x*g x) := by
        funext x
        dsimp [ψ,generalBumpTarget]
        ring
      rw [hp,integral_sub hgi (hInd.const_mul a),integral_const_mul,hI]
      dsimp [a]
      rw [div_mul_cancel₀ _ hAgn,sub_self]
    let w := hψ.toLp ψ
    have hinner : inner ℝ g w=0 := by
      rw [MeasureTheory.L2.inner_def]
      simp_rw [Real.inner_apply]
      calc
        _ = ∫ x,g x * ψ x ∂μ := by
          apply integral_congr_ae
          filter_upwards [hψ.coeFn_toLp] with x hx
          change g x*w x = g x*ψ x
          rw [show w x = ψ x from hx]
        _ = 0 := hpair
    have horth : w∈(densityPotentialSpace μ hr)ᗮᗮ := by
      apply (Submodule.mem_orthogonal _ _).2
      intro v hv
      obtain ⟨b,hb⟩:=general_orthogonal_multiple hK hr g v hg hgn hv
      rw [hb,real_inner_smul_left,hinner,mul_zero]
    refine ⟨A,ψ,hψ,hA,hAe,hb,?_,horth⟩
    intro x hx
    simp [ψ,generalBumpTarget,hx]
  · let ψ : K→ℝ := fun _=>1
    have hb : BoundedDens ψ := ⟨measurable_const,1,zero_le_one,by simp [ψ]⟩
    have hψ := boundedDens_memLp (μ:=μ) hb
    refine ⟨∅,ψ,hψ,MeasurableSet.empty,by simpa using he,hb,by simp [ψ],?_⟩
    apply (Submodule.mem_orthogonal _ _).2
    intro v hv
    have hvz : v=0 := by
      by_contra hz
      exact hn ⟨v,hv,hz⟩
    rw [hvz]
    simp

end GHRAOne
