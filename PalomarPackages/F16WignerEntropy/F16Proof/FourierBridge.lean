module
public import F16Proof.PhysicalModel
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Module

@[expose] public section
/-! Source-only Fourier-bridge draft: actual integral/plancherel agreement,
not an axiom supplied to the physical problem. -/
namespace F16
noncomputable section
open MeasureTheory Complex FourierTransform Filter Set
open scoped BigOperators ENNReal FourierTransform ComplexConjugate Real
  RealInnerProductSpace ComplexInnerProductSpace
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

section FourierAgreement
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- No smoothing hypothesis: equality follows from the pairing against all
compactly supported smooth test functions, using the already verified L²
Fourier transform and its compatibility with tempered distributions. -/
theorem fourier_integral_eq_L2 {f:E→ℂ} (h1:Integrable f volume)
    (h2:MemLp f 2 volume) :
    (𝓕 f) =ᵐ[volume] ((𝓕 (h2.toLp f) : Lp ℂ 2 volume) : E→ℂ) := by
  let F : Lp ℂ 2 (volume : Measure E) := h2.toLp f
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h1
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕 F)).locallyIntegrable (by norm_num))
  intro g hg hgcompact
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgcompact.comp_left rfl
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg
  let s : SchwartzMap E ℂ := hc.toSchwartzMap hs
  have hfub :
      (∫ x:E, (𝓕 f x)*s x) = ∫ x:E, f x*(𝓕 s x) := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (L:=innerₗ E) (ContinuousLinearMap.mul ℂ ℂ)
        Real.continuous_fourierChar continuous_inner h1 (s.integrable (μ:=volume))
    rw [flip_innerₗ] at h
    change (∫ x:E,(𝓕 f x)*s x) = ∫ x:E,f x*(𝓕 (s:E→ℂ) x) at h
    simpa only [SchwartzMap.fourier_coe] using h
  have ht := congrArg (fun D : TemperedDistribution E ℂ => D s)
    (Lp.fourier_toTemperedDistribution_eq F)
  simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply] at ht
  have hcoe :
      (∫ x:E, (𝓕 s x) • F x) = ∫ x:E, f x*(𝓕 s x) := by
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    change (𝓕 s x)*F x=f x*(𝓕 s x)
    rw [show F x=f x from hx]
    ring
  rw [hcoe,←hfub] at ht
  calc
    (∫ x:E, g x • (𝓕 f x))
        = ∫ x:E,(𝓕 f x)*s x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x=>by change (g x:ℂ)*(𝓕 f x)=(𝓕 f x)*(g x:ℂ); ring
    _ = ∫ x:E, s x • (𝓕 F : Lp ℂ 2 volume) x := ht
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x=>by rfl

/-- Inverse version, derived the same way; direct ordinary integral
translation/reflection proof keeps the convention explicit. -/
theorem fourierInv_integral_eq_L2 {f:E→ℂ} (h1:Integrable f volume)
    (h2:MemLp f 2 volume) :
    (𝓕⁻ f) =ᵐ[volume] ((𝓕⁻ (h2.toLp f) : Lp ℂ 2 volume) : E→ℂ) := by
  let F : Lp ℂ 2 (volume : Measure E) := h2.toLp f
  have hcont : Continuous (𝓕⁻ f) := by
    have he : (𝓕⁻ f)=(fun x:E=>(𝓕 f) (-x)) := funext (Real.fourierInv_eq_fourier_neg f)
    rw [he]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h1).comp continuous_neg
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕⁻ F)).locallyIntegrable (by norm_num))
  intro g hg hgcompact
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgcompact.comp_left rfl
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ g) :=
    Complex.ofRealCLM.contDiff.comp hg
  let s : SchwartzMap E ℂ := hc.toSchwartzMap hs
  have hfub :
      (∫ x:E, (𝓕⁻ f x)*s x) = ∫ x:E, f x*(𝓕⁻ s x) := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (μ:=volume) (L:=-(innerₗ E)) (ContinuousLinearMap.mul ℂ ℂ)
        Real.continuous_fourierChar continuous_inner.neg h1 (s.integrable (μ:=volume))
    have hflip : (-(innerₗ E)).flip=-(innerₗ E) := by
      ext x y
      simp [real_inner_comm]
    rw [hflip] at h
    change (∫ x:E,(𝓕⁻ f x)*s x) = ∫ x:E,f x*(𝓕⁻ (s:E→ℂ) x) at h
    simpa only [SchwartzMap.fourierInv_coe] using h
  have ht := congrArg (fun D : TemperedDistribution E ℂ => D s)
    (Lp.fourierInv_toTemperedDistribution_eq F)
  simp only [TemperedDistribution.fourierInv_apply,Lp.toTemperedDistribution_apply] at ht
  have hcoe :
      (∫ x:E, (𝓕⁻ s x) • F x) = ∫ x:E, f x*(𝓕⁻ s x) := by
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    change (𝓕⁻ s x)*F x=f x*(𝓕⁻ s x)
    rw [show F x=f x from hx]
    ring
  rw [hcoe,←hfub] at ht
  calc
    (∫ x:E, g x • (𝓕⁻ f x))
        = ∫ x:E,(𝓕⁻ f x)*s x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x=>by change (g x:ℂ)*(𝓕⁻ f x)=(𝓕⁻ f x)*(g x:ℂ); ring
    _ = ∫ x:E, s x • (𝓕⁻ F : Lp ℂ 2 volume) x := ht
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x=>by rfl

theorem inverse_memLp_two {f:E→ℂ} (h1:Integrable f volume)
    (h2:MemLp f 2 volume) : MemLp (𝓕⁻ f) 2 volume :=
  MemLp.ae_eq (fourierInv_integral_eq_L2 h1 h2).symm (Lp.memLp _)

/-- Literal bilinear Plancherel inner product, now for arbitrary L¹∩L²
integrands rather than Schwartz parameters. -/
theorem inverse_plancherel {f g:E→ℂ}
    (hf1:Integrable f volume) (hg1:Integrable g volume)
    (hf2:MemLp f 2 volume) (hg2:MemLp g 2 volume) :
    (∫ x:E,star (𝓕⁻ f x)*(𝓕⁻ g x))=∫ x:E,star (f x)*g x := by
  let F:=hf2.toLp f
  let G:=hg2.toLp g
  have h := (Lp.fourierTransformₗᵢ E ℂ).symm.inner_map_map F G
  change inner ℂ (𝓕⁻ F: Lp ℂ 2 volume) (𝓕⁻ G: Lp ℂ 2 volume)=inner ℂ F G at h
  simp only [MeasureTheory.L2.inner_def,RCLike.inner_apply',RCLike.star_def] at h
  change (∫ x:E,star ((𝓕⁻ F: Lp ℂ 2 volume) x)*(𝓕⁻ G: Lp ℂ 2 volume) x)=
    ∫ x:E,star (F x)*G x at h
  calc
    _ = ∫ x:E,star ((𝓕⁻ F: Lp ℂ 2 volume) x)*(𝓕⁻ G: Lp ℂ 2 volume) x := by
      apply integral_congr_ae
      filter_upwards [fourierInv_integral_eq_L2 hf1 hf2,
        fourierInv_integral_eq_L2 hg1 hg2] with x hx hy
      rw [hx,hy]
    _ = ∫ x:E,star (F x)*G x := h
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf2.coeFn_toLp,hg2.coeFn_toLp] with x hx hy
      rw [show F x=f x from hx,show G x=g x from hy]

theorem inverse_plancherel_sq {f:E→ℂ} (h1:Integrable f volume)
    (h2:MemLp f 2 volume) :
    (∫ x:E, ‖𝓕⁻ f x‖^2)=∫ x:E,‖f x‖^2 := by
  have h := congrArg Complex.re (inverse_plancherel h1 h1 h2 h2)
  have hi (a:E→ℂ) (ha:MemLp a 2 volume) :
      (∫ x:E,star (a x)*a x).re=∫ x:E,‖a x‖^2 := by
    have hm := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
    have hEq (x:E):star (a x)*a x=(‖a x‖^2:ℝ) := by
      rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.sq_norm]
    simp_rw [hEq]
    rw [integral_complex_ofReal]
    rfl
  rw [hi _ (inverse_memLp_two h1 h2),hi _ h2] at h
  exact h

end FourierAgreement

section Geometry
variable (m:ℕ)

/-- The (q,u)→(q/2+u,q/2−u) physical Jacobian, implemented as two
measure-preserving shears. -/
def crossCoordinates : Pos m×Pos m ≃ᵐ Pos m×Pos m where
  toFun x:=((1/2:ℝ) • x.1+x.2,(1/2:ℝ) • x.1-x.2)
  invFun x:=(x.1+x.2,(1/2:ℝ) • (x.1-x.2))
  left_inv x:=by
    apply Prod.ext
    · change ((1/2:ℝ) • x.1+x.2)+((1/2:ℝ) • x.1-x.2)=x.1
      module
    · change (1/2:ℝ) • (((1/2:ℝ) • x.1+x.2)-((1/2:ℝ) • x.1-x.2))=x.2
      module
  right_inv x:=by
    apply Prod.ext
    · change (1/2:ℝ) • (x.1+x.2)+(1/2:ℝ) • (x.1-x.2)=x.1
      module
    · change (1/2:ℝ) • (x.1+x.2)-(1/2:ℝ) • (x.1-x.2)=x.2
      module
  measurable_toFun:=by
    change Measurable (fun x:Pos m×Pos m=>((1/2:ℝ) • x.1+x.2,(1/2:ℝ) • x.1-x.2))
    fun_prop
  measurable_invFun:=by
    change Measurable (fun x:Pos m×Pos m=>(x.1+x.2,(1/2:ℝ) • (x.1-x.2)))
    fun_prop

theorem crossCoordinates_preserving :
    MeasurePreserving (crossCoordinates m)
      ((volume:Measure (Pos m)).prod volume) ((volume:Measure (Pos m)).prod volume) := by
  let μ := (volume : Measure (Pos m))
  have hshear : MeasurePreserving (fun x:Pos m×Pos m=>(x.1,x.2+(1/2:ℝ) • x.1))
      (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product (by fun_prop)
      (Eventually.of_forall fun x => (measurePreserving_add_right μ ((1/2:ℝ) • x)).map_eq)
  have h := (measurePreserving_prod_neg_add_swap μ μ).comp hshear
  change MeasurePreserving (crossCoordinates m) (μ.prod μ) (μ.prod μ)
  have he : (crossCoordinates m : Pos m×Pos m→Pos m×Pos m)=
      (fun z:Pos m×Pos m=>(z.2,-z.2+z.1)) ∘ (fun x:Pos m×Pos m=>(x.1,x.2+(1/2:ℝ) • x.1)) := by
    funext x
    apply Prod.ext
    · change (1/2:ℝ) • x.1+x.2=x.2+(1/2:ℝ) • x.1
      module
    · change (1/2:ℝ) • x.1-x.2=-(x.2+(1/2:ℝ) • x.1)+x.1
      module
  rw [he]
  exact h

@[ext] theorem phase_ext {x y:Phase m} (h1:x.fst=y.fst)(h2:x.snd=y.snd):x=y :=
  (WithLp.equiv 2 (Pos m×Pos m)).injective (Prod.ext h1 h2)

/-- Physical symplectic quarter rotation yielding the literal phase
exp(2π i(x·t−y·s)) in normalized coordinates. -/
def symplecticJ : Phase m ≃ₗᵢ[ℝ] Phase m where
  toFun z:=phasePair z.snd (-z.fst)
  invFun z:=phasePair (-z.snd) z.fst
  left_inv z:=by
    apply phase_ext m <;> simp [phasePair]
  right_inv z:=by
    apply phase_ext m <;> simp [phasePair]
  map_add' x y:=by
    apply phase_ext m <;> simp [phasePair,neg_add,add_comm]
  map_smul' c x:=by
    apply phase_ext m <;> simp [phasePair,smul_neg]
  norm_map' x:=by
    change ‖phasePair x.snd (-x.fst)‖=‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    simp [phasePair,add_comm]

def symFourierInt (f:Phase m→ℂ) (z:Phase m) : ℂ :=
  ∫ w:Phase m,Complex.exp ((2*Real.pi*
    (inner ℝ z.fst w.snd-inner ℝ z.snd w.fst):ℝ)*Complex.I)*f w

def symFourierLp (f:PhaseL2 m):PhaseL2 m :=
  Lp.compMeasurePreserving (symplecticJ m) (symplecticJ m).measurePreserving (𝓕 f)

theorem symFourierInt_eq (f:Phase m→ℂ) (z:Phase m) :
    symFourierInt m f z=(𝓕 f) (symplecticJ m z) := by
  rw [Real.fourier_eq']
  unfold symFourierInt
  apply integral_congr_ae
  exact Eventually.of_forall fun w=>by
    have he : inner ℝ w (symplecticJ m z)=
        inner ℝ w.fst z.snd-inner ℝ w.snd z.fst := by
      rw [WithLp.prod_inner_apply]
      change inner ℝ w.fst z.snd + inner ℝ w.snd (-z.fst)=_
      rw [inner_neg_right,sub_eq_add_neg]
    change Complex.exp ((↑(2*Real.pi*(inner ℝ z.fst w.snd-inner ℝ z.snd w.fst):ℝ))*Complex.I)*f w =
      Complex.exp ((↑(-2*Real.pi*inner ℝ w (symplecticJ m z):ℝ))*Complex.I) • f w
    rw [he]
    have h' : (-2*Real.pi*(inner ℝ w.fst z.snd-inner ℝ w.snd z.fst):ℝ)=
      2*Real.pi*(inner ℝ z.fst w.snd-inner ℝ z.snd w.fst) := by
      rw [real_inner_comm w.fst z.snd,real_inner_comm w.snd z.fst]
      ring
    rw [h']
    rfl

end Geometry
end
end F16
