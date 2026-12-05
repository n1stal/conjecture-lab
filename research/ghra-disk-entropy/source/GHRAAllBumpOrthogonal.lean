module
public import GHRAOneBump

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical ENNReal Topology InnerProductSpace
namespace GHRAOne
variable {K : Set ℂ} {μ : Measure K}

private def generalCenteredIndicator (μ : Measure K) (s : Set K) (x : K) : ℝ :=
  s.indicator (fun _ : K => (1:ℝ)) x - μ.real s

private theorem generalCenteredIndicator_bd (s : Set K) (hs : MeasurableSet s) :
    BoundedDens (generalCenteredIndicator μ s) := by
  refine ⟨(measurable_const.indicator hs).sub measurable_const,
    1+|μ.real s|,by positivity,?_⟩
  intro x
  unfold generalCenteredIndicator
  apply (abs_sub _ _).trans
  by_cases hx : x∈s <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,hx]

private theorem generalCenteredIndicator_mean [IsProbabilityMeasure μ]
    (s : Set K) (hs : MeasurableSet s) :
    (∫ x, generalCenteredIndicator μ s x ∂μ)=0 := by
  unfold generalCenteredIndicator
  rw [integral_sub ((integrable_const (1:ℝ)).indicator hs) (integrable_const _),
    integral_indicator hs]
  simp

/-- Without any equilibrium hypothesis, orthogonality to the potentials of
bounded zero-mean densities means that one's potential is almost everywhere constant. -/
theorem general_orthogonal_potential_constant [IsProbabilityMeasure μ]
    (hr : LogRows μ) (g : Lp ℝ 2 μ) (hg : g ∈ (densityPotentialSpace μ hr)ᗮ) :
    densityPotential μ (g : K→ℝ) =ᵐ[μ]
      (fun _ => ∫ x, densityPotential μ (g : K→ℝ) x ∂μ) := by
  have hgLp : MemLp (g : K→ℝ) 2 μ := Lp.memLp g
  have hgi := hgLp.integrable (by norm_num)
  let T := densityPotential μ (g : K→ℝ)
  have hTi : Integrable T μ := densityPotential_integrable hr hgi
  let a : ℝ := ∫ x, T x ∂μ
  have hz : (fun x => T x-a) =ᵐ[μ] 0 := by
    apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
    · exact fun _ _ _ => (hTi.sub (integrable_const a)).integrableOn
    · intro s hs _
      let f:=generalCenteredIndicator μ s
      have hf : BoundedDens f := generalCenteredIndicator_bd s hs
      have hfm : (∫ x,f x ∂μ)=0 := generalCenteredIndicator_mean s hs
      have hT := densityPotential_memLp hr hf
      let u:=hT.toLp (densityPotential μ f)
      have hu : u ∈ densityPotentialSpace μ hr :=
        ⟨f,hf,hfm,hT.coeFn_toLp⟩
      have hor := (Submodule.mem_orthogonal _ _).1 hg u hu
      have hpair : (∫ x, (g x) * densityPotential μ f x ∂μ)=0 := by
        have he : (∫ x, (g x) * densityPotential μ f x ∂μ) = inner ℝ u g := by
          rw [MeasureTheory.L2.inner_def]
          apply integral_congr_ae
          filter_upwards [hT.coeFn_toLp] with x hx
          rw [Real.inner_apply]
          change g x * densityPotential μ f x = u x * g x
          rw [show u x = densityPotential μ f x from hx,mul_comm]
        exact he.trans hor
      rw [densityPotential_pair_swap hr hgLp (boundedDens_memLp hf)] at hpair
      change (∫ x, f x * T x ∂μ) = 0 at hpair
      have hInd : Integrable (fun x => s.indicator (fun _ : K => (1:ℝ)) x * T x) μ := by
        apply hTi.bdd_mul (c:=1) (measurable_const.indicator hs).aestronglyMeasurable
        exact Eventually.of_forall fun x => by
          by_cases hx:x∈s <;> simp [hx]
      have hI : (∫ x, s.indicator (fun _ : K => (1:ℝ)) x * T x ∂μ) =
          ∫ x in s, T x ∂μ := by
        rw [←integral_indicator hs]
        congr 1
        funext x
        by_cases hx:x∈s <;> simp [hx]
      have he : (∫ x, f x * T x ∂μ) =
          (∫ x in s, T x ∂μ) - μ.real s * a := by
        dsimp only [f,generalCenteredIndicator]
        simp_rw [sub_mul]
        rw [integral_sub hInd (hTi.const_mul _),integral_const_mul,hI]
      rw [he] at hpair
      rw [integral_sub hTi.integrableOn (integrable_const a),setIntegral_const,smul_eq_mul]
      exact hpair
  filter_upwards [hz] with x hx
  change T x-a=0 at hx
  exact sub_eq_zero.mp hx

/-- Strict conditional negativity of log energy makes the mean functional
injective on the orthogonal complement: a zero-mean orthogonal vector vanishes. -/
theorem general_orthogonal_mean_zero [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hK : IsCompact K) (hr : LogRows μ) (g : Lp ℝ 2 μ)
    (hg : g ∈ (densityPotentialSpace μ hr)ᗮ)
    (hm : (∫ x, g x ∂μ)=0) : g=0 := by
  have hgLp : MemLp (g : K→ℝ) 2 μ := Lp.memLp g
  have hconst := general_orthogonal_potential_constant hr g hg
  have henergy : (∫ p : K × K,logKernel p.1 p.2*g p.1*g p.2 ∂(μ.prod μ))=0 := by
    rw [←densityPotential_pair hr hgLp hgLp]
    calc
      _ = ∫ x, g x * (∫ y, densityPotential μ (g:K→ℝ) y ∂μ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hconst] with x hx
        rw [hx]
      _ = 0 := by rw [integral_mul_const,hm,zero_mul]
  have hzero : (g : K→ℝ) =ᵐ[μ] 0 := by
    by_contra hnz
    have hneg := strict_signed_log_energy hK μ g hgLp hm
      (logBilinear_integrable hr hgLp hgLp) hnz
    linarith only [henergy,hneg]
  exact Lp.ext (hzero.trans (Lp.coeFn_zero ℝ 2 μ).symm)

theorem general_orthogonal_mean_injective [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hK : IsCompact K) (hr : LogRows μ) (g h : Lp ℝ 2 μ)
    (hg : g ∈ (densityPotentialSpace μ hr)ᗮ)
    (hh : h ∈ (densityPotentialSpace μ hr)ᗮ)
    (hm : (∫ x, g x ∂μ) = ∫ x,h x ∂μ) : g=h := by
  have hsub : g-h ∈ (densityPotentialSpace μ hr)ᗮ := Submodule.sub_mem _ hg hh
  have hgi := (Lp.memLp g).integrable (show (1:ℝ≥0∞)≤2 by norm_num)
  have hhi := (Lp.memLp h).integrable (show (1:ℝ≥0∞)≤2 by norm_num)
  have hsubmean : (∫ x,(g-h) x ∂μ)=0 := by
    calc
      _ = ∫ x, g x-h x ∂μ := integral_congr_ae (Lp.coeFn_sub g h)
      _ = 0 := by rw [integral_sub hgi hhi,hm,sub_self]
  exact sub_eq_zero.mp (general_orthogonal_mean_zero hK hr (g-h) hsub hsubmean)

/-- Any nonzero orthogonal vector spans the whole orthogonal complement. -/
theorem general_orthogonal_multiple [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hK : IsCompact K) (hr : LogRows μ) (g h : Lp ℝ 2 μ)
    (hg : g ∈ (densityPotentialSpace μ hr)ᗮ) (hgn : g≠0)
    (hh : h ∈ (densityPotentialSpace μ hr)ᗮ) :
    ∃ a : ℝ, h=a • g := by
  have hgmean : (∫ x,g x ∂μ)≠0 := fun hz => hgn
    (general_orthogonal_mean_zero hK hr g hg hz)
  let a : ℝ := (∫ x,h x ∂μ)/(∫ x,g x ∂μ)
  refine ⟨a, general_orthogonal_mean_injective hK hr h (a • g) hh
    (Submodule.smul_mem _ a hg) ?_⟩
  calc
    _ = a * (∫ x,g x ∂μ) := by dsimp [a]; exact (div_mul_cancel₀ _ hgmean).symm
    _ = ∫ x,a*g x ∂μ := (integral_const_mul _ _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul a g] with x hx
      simpa only [Pi.smul_apply,smul_eq_mul] using hx.symm

/-- A genuine L² target in the double orthogonal complement can be approximated
by bounded zero-mean potentials as closely as desired. -/
theorem general_densityPotential_approx [IsProbabilityMeasure μ]
    (hr : LogRows μ) (ψ : K→ℝ) (hψ : MemLp ψ 2 μ)
    (horth : hψ.toLp ψ ∈ (densityPotentialSpace μ hr)ᗮᗮ)
    (η : ℝ) (hη : 0<η) :
    ∃ f : K→ℝ, BoundedDens f ∧ (∫ x,f x ∂μ)=0 ∧
      (∫ x, (densityPotential μ f x-ψ x)^2 ∂μ)<η := by
  let R := densityPotentialSpace μ hr
  let w := hψ.toLp ψ
  have hw : w ∈ Rᗮᗮ := horth
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hw
  have hw' : w ∈ closure (R : Set (Lp ℝ 2 μ)) := hw
  obtain ⟨u,hu,hdu⟩:=Metric.mem_closure_iff.1 hw' (Real.sqrt η) (Real.sqrt_pos.2 hη)
  obtain ⟨f,hf,hfm,huf⟩:=hu
  refine ⟨f,hf,hfm,?_⟩
  have hd : ‖u-w‖ < Real.sqrt η := by
    rw [← dist_eq_norm, dist_comm u w]
    exact hdu
  have he : (∫ x,(densityPotential μ f x-ψ x)^2 ∂μ)=‖u-w‖^2 := by
    rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    simp_rw [Real.inner_apply]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u w,huf,hψ.coeFn_toLp] with x hx hu hw
    have h : (u-w) x = densityPotential μ f x-ψ x := by
      simpa only [Pi.sub_apply,hu,show w x=ψ x from hw] using hx
    rw [h,pow_two]
  rw [he]
  nlinarith [Real.sq_sqrt hη.le,norm_nonneg (u-w),Real.sqrt_pos.2 hη]

end GHRAOne
