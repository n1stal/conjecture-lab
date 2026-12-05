module
public import GHRAOneBumpKernel
public import GHRAOneEnergy
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical ENNReal Topology InnerProductSpace
namespace GHRAOne
variable {K : Set ℂ} {μ : Measure K}

private theorem bd_zero : BoundedDens (fun _ : K => (0:ℝ)) :=
  ⟨measurable_const,0,le_rfl,by simp⟩

private theorem bd_add {f g : K → ℝ} (hf : BoundedDens f) (hg : BoundedDens g) :
    BoundedDens (fun x => f x+g x) := by
  obtain ⟨hf,A,hA,ha⟩:=hf
  obtain ⟨hg,B,hB,hb⟩:=hg
  exact ⟨hf.add hg,A+B,add_nonneg hA hB,fun x =>
    (abs_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

private theorem bd_smul {f : K → ℝ} (hf : BoundedDens f) (a : ℝ) :
    BoundedDens (fun x => a*f x) := by
  obtain ⟨hf,A,hA,ha⟩:=hf
  refine ⟨measurable_const.mul hf,|a| * A,mul_nonneg (abs_nonneg _) hA,?_⟩
  intro x
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (ha x) (abs_nonneg _)

private theorem bd_integrable [IsFiniteMeasure μ] {f : K → ℝ}
    (hf : BoundedDens f) : Integrable f μ :=
  (boundedDens_memLp (μ:=μ) hf).integrable (by norm_num)

/-- Range of the potential applied to bounded measurable zero-mean densities,
    represented in the real Hilbert space L². -/
def densityPotentialSpace (μ : Measure K) [IsProbabilityMeasure μ]
    (hr : LogRows μ) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {u | ∃ f : K → ℝ, BoundedDens f ∧
    (∫ x, f x ∂μ)=0 ∧ (u : K → ℝ) =ᵐ[μ] densityPotential μ f}
  zero_mem' := by
    refine ⟨fun _=>0,bd_zero,by simp,?_⟩
    filter_upwards [Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=μ)] with x hx
    simpa [densityPotential] using hx
  add_mem' := by
    rintro u v ⟨f,hf,hfm,hu⟩ ⟨g,hg,hgm,hv⟩
    refine ⟨fun x=>f x+g x,bd_add hf hg,?_,?_⟩
    · rw [integral_add (bd_integrable hf) (bd_integrable hg),hfm,hgm,add_zero]
    · filter_upwards [Lp.coeFn_add u v,hu,hv,densityPotential_add_ae hr hf hg] with x ha hb hc hd
      simpa only [Pi.add_apply,hb,hc,hd] using ha
  smul_mem' := by
    rintro a u ⟨f,hf,hfm,hu⟩
    refine ⟨fun x=>a*f x,bd_smul hf a,?_ ,?_⟩
    · rw [integral_const_mul,hfm,mul_zero]
    · filter_upwards [Lp.coeFn_smul a u,hu] with x ha hb
      simpa [Pi.smul_apply,smul_eq_mul,hb,densityPotential_mul] using ha

private def centeredIndicator (μ : Measure K) (s : Set K) (x : K) : ℝ :=
  s.indicator (fun _ : K => (1:ℝ)) x - μ.real s

private theorem centeredIndicator_bd (s : Set K) (hs : MeasurableSet s) :
    BoundedDens (centeredIndicator μ s) := by
  refine ⟨(measurable_const.indicator hs).sub measurable_const,
    1+|μ.real s|,by positivity,?_⟩
  intro x
  unfold centeredIndicator
  apply (abs_sub _ _).trans
  by_cases hx : x∈s <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,hx]

private theorem centeredIndicator_mean [IsProbabilityMeasure μ]
    (s : Set K) (hs : MeasurableSet s) :
    (∫ x, centeredIndicator μ s x ∂μ)=0 := by
  unfold centeredIndicator
  rw [integral_sub ((integrable_const (1:ℝ)).indicator hs) (integrable_const _),
    integral_indicator hs]
  simp

/-- An orthogonal vector has potential zero: centered indicators test every measurable
    set, and its potential has zero mean by the equilibrium identity. -/
theorem orthogonal_densityPotential_zero [IsProbabilityMeasure μ]
    (hr : LogRows μ) (hU : ∀ᵐ x ∂μ, logPotential μ x=0)
    (g : Lp ℝ 2 μ) (hg : g ∈ (densityPotentialSpace μ hr)ᗮ) :
    densityPotential μ (g : K→ℝ) =ᵐ[μ] 0 := by
  have hgLp : MemLp (g : K→ℝ) 2 μ := Lp.memLp g
  have hgi := hgLp.integrable (by norm_num)
  have hTg := densityPotential_integrable hr hgi
  have hmean := densityPotential_mean_zero hr hU hgi
  apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun _ _ _ => hTg.integrableOn
  · intro s hs _
    let f:=centeredIndicator μ s
    have hf : BoundedDens f := centeredIndicator_bd s hs
    have hfm : (∫ x,f x ∂μ)=0 := centeredIndicator_mean s hs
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
    have hInd : Integrable (fun x => s.indicator (fun _ : K => (1:ℝ)) x *
          densityPotential μ (g : K→ℝ) x) μ := by
      apply hTg.bdd_mul (c:=1) (measurable_const.indicator hs).aestronglyMeasurable
      exact Eventually.of_forall fun x => by
        by_cases hx:x∈s <;> simp [hx]
    have he : (∫ x, f x * densityPotential μ (g : K→ℝ) x ∂μ) =
        ∫ x in s, densityPotential μ (g : K→ℝ) x ∂μ := by
      dsimp [f,centeredIndicator]
      simp_rw [sub_mul]
      rw [integral_sub hInd (hTg.const_mul _),integral_const_mul,hmean,mul_zero,sub_zero]
      rw [←integral_indicator hs]
      congr 1
      funext x
      by_cases hx:x∈s <;> simp [hx]
    rw [he] at hpair
    exact hpair

/-- Strict negative signed energy forces every vector orthogonal to the range
    to be almost everywhere constant. -/
theorem orthogonal_densityPotential_constant [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hK : IsCompact K) (hr : LogRows μ) (hU : ∀ᵐ x ∂μ, logPotential μ x=0)
    (g : Lp ℝ 2 μ) (hg : g ∈ (densityPotentialSpace μ hr)ᗮ) :
    (g : K→ℝ) =ᵐ[μ] fun _ => ∫ x, g x ∂μ := by
  let m:ℝ:=∫ x,g x ∂μ
  let v:K→ℝ:=fun x=>g x-m
  have hgLp : MemLp (g : K→ℝ) 2 μ:=Lp.memLp g
  have hgi := hgLp.integrable (by norm_num)
  have hv : MemLp v 2 μ := hgLp.sub (memLp_const m)
  have hm : (∫ x,v x ∂μ)=0 := by
    dsimp [v]
    rw [integral_sub hgi (integrable_const _)]
    simp [m]
  have hTv : densityPotential μ v =ᵐ[μ] 0 := by
    have hgr := (logTimes_right hr hgi).prod_right_ae
    obtain ⟨B,hB,hrow⟩:=hr
    filter_upwards [hgr,hrow,hU,orthogonal_densityPotential_zero
      (μ:=μ) ⟨B,hB,hrow⟩ hU g (by exact hg)] with x hx hrowx hUx hgx
    unfold densityPotential at hgx ⊢
    dsimp [v]
    simp_rw [mul_sub]
    rw [integral_sub hx (hrowx.1.mul_const _),integral_mul_const]
    change (∫ y, logKernel x y * g y ∂μ) -
      (logPotential μ x)*m = 0
    simpa [hgx,hUx]
  have henergy : (∫ p : K × K,logKernel p.1 p.2*v p.1*v p.2 ∂(μ.prod μ))=0 := by
    rw [←densityPotential_pair hr hv hv]
    calc
      _ = ∫ _x : K,(0:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hTv] with x hx
        simp [hx]
      _ = 0 := by simp
  have hvz : v =ᵐ[μ] 0 := by
    by_contra hnz
    have hneg:=strict_signed_log_energy hK μ v hv hm (logBilinear_integrable hr hv hv) hnz
    linarith [henergy]
  filter_upwards [hvz] with x hx
  change g x-m=0 at hx
  exact sub_eq_zero.mp hx

/-- Any mean-zero L² function belongs to the closure of the bounded zero-mean
    density-potential space. This gives genuine L² approximation. -/
theorem densityPotential_approx [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hK : IsCompact K) (hr : LogRows μ) (hU : ∀ᵐ x ∂μ, logPotential μ x=0)
    (ψ : K→ℝ) (hψ : MemLp ψ 2 μ) (hmean : (∫ x, ψ x ∂μ)=0)
    (η : ℝ) (hη : 0<η) :
    ∃ f : K→ℝ, BoundedDens f ∧ (∫ x,f x ∂μ)=0 ∧
      (∫ x, (densityPotential μ f x-ψ x)^2 ∂μ)<η := by
  let R := densityPotentialSpace μ hr
  let w := hψ.toLp ψ
  have hw : w ∈ Rᗮᗮ := by
    apply (Submodule.mem_orthogonal _ _).2
    intro g hg
    have hgc := orthogonal_densityPotential_constant hK hr hU g hg
    rw [MeasureTheory.L2.inner_def]
    simp_rw [Real.inner_apply]
    calc
      _ = ∫ x, (∫ y,g y ∂μ)*ψ x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hgc,hψ.coeFn_toLp] with x hx hy
        change g x*w x = _
        rw [hx,show w x=ψ x from hy]
      _ = 0 := by rw [integral_const_mul,hmean,mul_zero]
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
