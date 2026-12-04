module

/- Source-only. Joint L¹ is proved through compact support and two true
   fibre derivatives of the partialTransform Fourier transform; no integrability axiom. -/
public import InnerProof.InnerPackets
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false

noncomputable section
open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology FourierTransform ComplexConjugate
namespace InnerInterference

/-- Exact affine Lebesgue substitution; no integrability assumption is needed
because both sides use the same Bochner integral totalization. -/
theorem integral_affine (f : ℝ → ℂ) (a b : ℝ) :
    (∫ y : ℝ, f (a * y + b)) =
      (↑|a⁻¹| : ℂ) * ∫ y : ℝ, f y := by
  calc
    _ = |a⁻¹| • (∫ y : ℝ, f (y + b)) :=
      Measure.integral_comp_mul_left (fun y => f (y + b)) a
    _ = _ := by
      rw [integral_add_right_eq_self]
      simp [RCLike.real_smul_eq_coe_mul]

/-- Complex compact smooth wave; no imposed normalization or realness for the analytic lemmas. -/
structure Wave where
  f : ℝ → ℂ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

instance : CoeFun Wave (fun _ => ℝ → ℂ) := ⟨Wave.f⟩

def wave (i : Fin 3) : Wave where
  f x := (packet i x : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp (packet_smooth i)
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (center i) 1)
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq]
    by_contra! h
    exact hx (by simp [packet_zero i h.le])

theorem wave_real (i : Fin 3) (x : ℝ) :
    star (wave i x) = wave i x := by
  simp [wave]

theorem wave_zero (i : Fin 3) {x : ℝ} (hx : 1 ≤ |x-center i|) :
    wave i x = 0 := by simp [wave, packet_zero i hx]

theorem wave_orthogonal (i j : Fin 3) :
    (∫ x : ℝ, wave i x * wave j x) = if i=j then 1 else 0 := by
  calc
    _ = ∫ x : ℝ, Complex.ofReal (packet i x * packet j x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp [wave,Complex.ofReal_mul]
    _ = Complex.ofReal (∫ x : ℝ, packet i x * packet j x) := integral_complex_ofReal
    _ = _ := by rw [packet_orthogonal]; split <;> simp

theorem wave_dot_integrable (i j : Fin 3) :
    Integrable (fun x : ℝ => wave i x * wave j x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (wave i).smooth.continuous.mul (wave j).smooth.continuous
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (center i) 1)
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq]
    by_contra! h
    exact hx (by change wave i x*wave j x=0;rw [wave_zero i h.le,zero_mul])

def phaseExp (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

@[simp] theorem phaseExp_zero : phaseExp 0 = 1 := by simp [phaseExp]

theorem phaseExp_add (s t : ℝ) :
    phaseExp (s+t) = phaseExp s * phaseExp t := by
  simp [phaseExp, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] theorem phaseExp_norm (t : ℝ) : ‖phaseExp t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

@[simp] theorem phaseExp_star (t : ℝ) : star (phaseExp t) = phaseExp (-t) := by
  change conj (Complex.exp ((t:ℂ)*Complex.I)) =
    Complex.exp (((-t:ℝ):ℂ)*Complex.I)
  rw [← Complex.exp_conj]
  simp [Complex.ofReal_neg]

theorem phaseExp_continuous : Continuous phaseExp := by
  unfold phaseExp
  fun_prop

def tau : ℝ := 2 * Real.pi

theorem tau_pos : 0 < tau := by unfold tau; positivity

theorem fourier_minus (f : ℝ → ℂ) (w : ℝ) :
    𝓕 f w = ∫ y : ℝ, phaseExp (-(tau*y*w)) * f y := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with y
  simp [phaseExp, tau, smul_eq_mul]

theorem fourier_plus (f : ℝ → ℂ) (w : ℝ) :
    𝓕⁻ f w = ∫ y : ℝ, phaseExp (tau*y*w) * f y := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_minus]
  apply integral_congr_ae
  filter_upwards with y
  congr 2 <;> ring

/-- Every compact support fits inside a positive radius. -/
theorem compact_radius {E : Type*} [NormedAddCommGroup E]
    (f : E → ℂ) (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ z, R < ‖z‖ → f z = 0 := by
  have hc : IsCompact (tsupport f) := hf
  obtain ⟨r,hr⟩ := hc.isBounded.subset_closedBall (0 : E)
  refine ⟨max 1 r, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro z hz
  by_contra h
  have hm := hr (subset_tsupport f h)
  rw [Metric.mem_closedBall, dist_zero_right] at hm
  exact (not_lt_of_ge (hm.trans (le_max_right 1 r))) hz

theorem compact_of_radius {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (f : E → ℂ) (R : ℝ) (hz : ∀ z, R < ‖z‖ → f z = 0) :
    HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) R)
  intro z hm
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hm (hz z h)

theorem kernel_compact (f g : Wave) :
    HasCompactSupport (fun z : Phase => f (z.1+z.2/2)*g (z.1-z.2/2)) := by
  obtain ⟨R,hR,hr⟩ := compact_radius f.f f.compact
  obtain ⟨S,hS,hs⟩ := compact_radius g.f g.compact
  apply compact_of_radius _ (R+S)
  intro z hz
  by_contra h
  have ha : |z.1+z.2/2| ≤ R := by
    by_contra! hp
    exact h (by rw [hr _ (by simpa [Real.norm_eq_abs] using hp),zero_mul])
  have hb : |z.1-z.2/2| ≤ S := by
    by_contra! hp
    exact h (by rw [hs _ (by simpa [Real.norm_eq_abs] using hp),mul_zero])
  rcases abs_le.mp ha with ⟨ha0,ha1⟩
  rcases abs_le.mp hb with ⟨hb0,hb1⟩
  have h1 : |z.1| ≤ R+S := abs_le.mpr ⟨by linarith,by linarith⟩
  have h2 : |z.2| ≤ R+S := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hz
  exact not_lt_of_ge (max_le h1 h2) hz

def jointKernel (f g : Wave) (z : Phase) : ℂ :=
  f (z.1+z.2/2)*g (z.1-z.2/2)

theorem jointKernel_smooth (f g : Wave) : ContDiff ℝ ∞ (jointKernel f g) := by
  unfold jointKernel
  exact (f.smooth.comp (by fun_prop)).mul (g.smooth.comp (by fun_prop))

theorem fibre_smooth {H : Phase → ℂ} (h : ContDiff ℝ ∞ H) (x : ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ => H (x,y)) := h.comp (by fun_prop)

theorem fibre_compact {H : Phase → ℂ} (h : HasCompactSupport H) (x : ℝ) :
    HasCompactSupport (fun y : ℝ => H (x,y)) := by
  obtain ⟨R,_,hR⟩ := compact_radius H h
  apply compact_of_radius _ R
  intro y hy
  exact hR (x,y) (hy.trans_le (norm_snd_le (x,y)))

theorem fibre_integrable {H : Phase → ℂ} (hs : Continuous H)
    (hc : HasCompactSupport H) (x : ℝ) :
    Integrable (fun y : ℝ => H (x,y)) :=
  (hs.comp (by fun_prop)).integrable_of_hasCompactSupport (fibre_compact hc x)

/-- Uniform absolute-integral bound, using only a compact radius and the
global supremum of the continuous compactly supported function. -/
theorem uniform_fibre_L1 {H : Phase → ℂ}
    (hs : Continuous H) (hc : HasCompactSupport H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, (∫ y : ℝ, ‖H (x,y)‖) ≤ C := by
  obtain ⟨R,hR,hzero⟩ := compact_radius H hc
  obtain ⟨B,hB⟩ := hs.norm.bddAbove_range_of_hasCompactSupport hc.norm
  let S : Set ℝ := Icc (-R) R
  let g : ℝ → ℝ := S.indicator (fun _ => max B 0)
  have hgi : Integrable g := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    exact integrableOn_const (isCompact_Icc.measure_ne_top)
  have hb : ∀ x y : ℝ, ‖H (x,y)‖ ≤ g y := by
    intro x y
    by_cases hy : y ∈ S
    · dsimp [g]
      rw [indicator_of_mem hy]
      exact (hB ⟨(x,y),rfl⟩).trans (le_max_left _ _)
    · dsimp [g]
      rw [indicator_of_notMem hy]
      have hya : R < |y| := by
        by_contra! h
        exact hy (abs_le.mp h)
      rw [hzero (x,y) (by
        apply hya.trans_le
        simpa [Real.norm_eq_abs] using norm_snd_le (x,y)), norm_zero]
  refine ⟨∫ y, g y, integral_nonneg (fun y => ?_), ?_⟩
  · exact (norm_nonneg (H (0,y))).trans (hb 0 y)
  · intro x
    exact integral_mono (fibre_integrable hs hc x).norm hgi (hb x)

/-- Actual vertical derivative as evaluation of the joint Fréchet derivative. -/
def dy (H : Phase → ℂ) (z : Phase) : ℂ :=
  fderiv ℝ H z (0,1)

theorem dy_smooth {H : Phase → ℂ} (hs : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (dy H) := by
  have hh : ContDiff ℝ ∞ (fun p : Phase×Phase => fderiv ℝ H p.1 p.2) :=
    hs.contDiff_fderiv_apply (m:=∞) (by simp)
  exact hh.comp (by fun_prop : ContDiff ℝ ∞ (fun z : Phase => (z,((0:ℝ),(1:ℝ)))))

theorem dy_compact {H : Phase → ℂ} (hc : HasCompactSupport H) :
    HasCompactSupport (dy H) :=
  hc.fderiv_apply (𝕜 := ℝ) (0,1)

theorem fibre_hasDeriv {H : Phase → ℂ} (hs : ContDiff ℝ ∞ H) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => H (x,t)) (dy H (x,y)) y := by
  have h0 : HasDerivAt (fun t : ℝ => (x,t)) ((0:ℝ),(1:ℝ)) y := by
    exact (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact (hs.differentiable (by simp) (x,y)).hasFDerivAt.comp_hasDerivAt y h0

theorem fibre_deriv {H : Phase → ℂ} (hs : ContDiff ℝ ∞ H) (x : ℝ) :
    deriv (fun y : ℝ => H (x,y)) = fun y => dy H (x,y) := by
  ext y
  exact (fibre_hasDeriv hs x y).deriv

/-- The unnormalized actual momentum transform, with positive sign. -/
def partialTransform (H : Phase → ℂ) (z : Phase) : ℂ :=
  𝓕⁻ (fun y : ℝ => H (z.1,y)) (z.2/tau)

theorem partial_raw (H : Phase → ℂ) (z : Phase) :
    partialTransform H z = ∫ y : ℝ, phaseExp (z.2*y) * H (z.1,y) := by
  rw [partialTransform, fourier_plus]
  apply integral_congr_ae
  filter_upwards with y
  congr 2
  field_simp [tau_pos.ne'] <;> ring

theorem partial_measurable {H : Phase → ℂ} (h : Continuous H) :
    StronglyMeasurable (partialTransform H) := by
  have hC : Continuous (fun w : Phase × ℝ =>
      phaseExp (w.1.2*w.2)*H (w.1.1,w.2)) :=
    (phaseExp_continuous.comp (by fun_prop)).mul (h.comp (by fun_prop))
  have hM : StronglyMeasurable (fun z : Phase =>
      ∫ y : ℝ, phaseExp (z.2*y)*H (z.1,y)) :=
    hC.stronglyMeasurable.integral_prod_right'
  have he : partialTransform H = (fun z : Phase =>
      ∫ y : ℝ, phaseExp (z.2*y)*H (z.1,y)) := funext (partial_raw H)
  rw [he]
  exact hM

theorem partial_zero_x {H : Phase → ℂ} {R : ℝ}
    (hR : ∀ z, R < ‖z‖ → H z = 0) (z : Phase) (hz : R < |z.1|) :
    partialTransform H z = 0 := by
  rw [partial_raw]
  have hzero : ∀ y : ℝ, H (z.1,y) = 0 := fun y =>
    hR _ (hz.trans_le (by simpa [Real.norm_eq_abs] using norm_fst_le (z.1,y)))
  simp [hzero]

/-- Derivative of the true scalar phase factor on the real variable. -/
theorem phase_derivative (p y : ℝ) :
    HasDerivAt (fun t : ℝ => phaseExp (p*t))
      (((p:ℂ)*Complex.I)*phaseExp (p*y)) y := by
  have hR : HasDerivAt (fun t : ℝ => p*t) p y := by
    simpa using (hasDerivAt_id' y).const_mul p
  have hc := hR.ofReal_comp
  have hh := (hc.mul_const Complex.I).cexp
  simpa [phaseExp,mul_comm] using hh

/-- Phase times any genuine L¹ fibre is L¹. -/
theorem phase_times_integrable {g : ℝ → ℂ} (hg : Integrable g) (p : ℝ) :
    Integrable (fun y : ℝ => phaseExp (p*y)*g y) := by
  apply hg.bdd_mul (c:=1)
  · exact (phaseExp_continuous.comp (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall (fun _ => by simp)

/-- Direct integration by parts on the whole real line. This avoids an
extra imported Fourier-derivative development. All three products are
ordinary L¹ functions, by compact support of H and its vertical derivative. -/
theorem partial_dy_relation {H : Phase → ℂ}
    (hs : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) (z : Phase) :
    partialTransform (dy H) z =
      -((z.2:ℂ)*Complex.I)*partialTransform H z := by
  let u : ℝ → ℂ := fun y => phaseExp (z.2*y)
  let up : ℝ → ℂ := fun y => ((z.2:ℂ)*Complex.I)*u y
  let v : ℝ → ℂ := fun y => H (z.1,y)
  let vp : ℝ → ℂ := fun y => dy H (z.1,y)
  have hv : Integrable v := fibre_integrable hs.continuous hc z.1
  have hvp : Integrable vp :=
    fibre_integrable (dy_smooth hs).continuous (dy_compact hc) z.1
  have huv : Integrable (fun y => u y*v y) := phase_times_integrable hv z.2
  have huvp : Integrable (fun y => u y*vp y) := phase_times_integrable hvp z.2
  have hupv : Integrable (fun y => up y*v y) := by
    convert huv.const_mul ((z.2:ℂ)*Complex.I) using 1
    ext y
    unfold up
    ring
  have hb := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u:=u) (v:=v) (u':=up) (v':=vp)
    (fun y _ => phase_derivative z.2 y)
    (fun y _ => fibre_hasDeriv hs z.1 y)
    huvp hupv huv
  rw [partial_raw,partial_raw]
  change (∫ y : ℝ, u y*vp y)=_
  rw [hb]
  have he : (∫ y : ℝ, up y*v y) =
      ((z.2:ℂ)*Complex.I)*(∫ y : ℝ, u y*v y) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    unfold up
    ring
  rw [he]
  change _ = -((z.2:ℂ)*Complex.I)*(∫ y : ℝ, u y*v y)
  ring

/-- Both unweighted and quadratic-decay bounds from true compact-kernel IBP. -/
theorem partial_decay {H : Phase → ℂ}
    (hs : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase, ‖partialTransform H z‖ ≤ C/(1+z.2^2) := by
  have hs1 : ContDiff ℝ ∞ (dy H) := dy_smooth hs
  have hs2 : ContDiff ℝ ∞ (dy (dy H)) := dy_smooth hs1
  have hc1 : HasCompactSupport (dy H) := dy_compact hc
  have hc2 : HasCompactSupport (dy (dy H)) := dy_compact hc1
  obtain ⟨B0,hB0,h0⟩ := uniform_fibre_L1 hs.continuous hc
  obtain ⟨B2,hB2,h2⟩ := uniform_fibre_L1 hs2.continuous hc2
  refine ⟨B0+B2,add_nonneg hB0 hB2,?_⟩
  intro z
  have hA : ‖partialTransform H z‖ ≤ B0 := by
    rw [partialTransform,Real.fourierInv_eq_fourier_neg]
    exact (Real.norm_fourier_le_integral_norm _ _).trans (h0 z.1)
  have hC2 : ‖partialTransform (dy (dy H)) z‖≤B2 := by
    rw [partialTransform,Real.fourierInv_eq_fourier_neg]
    exact (Real.norm_fourier_le_integral_norm _ _).trans (h2 z.1)
  have hB : z.2^2*‖partialTransform H z‖≤B2 := by
    calc
      _ = ‖partialTransform (dy (dy H)) z‖ := by
        rw [partial_dy_relation hs1 hc1,partial_dy_relation hs hc]
        simp only [norm_mul,norm_neg,Complex.norm_real,Complex.norm_I,
          mul_one,Real.norm_eq_abs]
        rw [← mul_assoc,← pow_two,sq_abs]
      _ ≤ _ := hC2
  apply (le_div_iff₀ (by positivity : 0<1+z.2^2)).2
  calc
    _ = ‖partialTransform H z‖ + z.2^2*‖partialTransform H z‖ := by ring
    _ ≤ B0+B2 := add_le_add hA hB

/-- In particular the partialTransform transform of a joint compact smooth kernel is
an actual L¹ function on the two-dimensional Lebesgue phase space. -/
theorem partial_integrable {H : Phase → ℂ}
    (hs : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    Integrable (partialTransform H) := by
  obtain ⟨C,hC,hbound⟩ := partial_decay hs hc
  obtain ⟨R,hR,hzero⟩ := compact_radius H hc
  let g : ℝ → ℝ := (Icc (-R) R).indicator (fun _ => C)
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const isCompact_Icc.measure_ne_top)
  have hq : Integrable (fun p : ℝ => (1+p^2)⁻¹) := by
    have hp := integrable_rpow_neg_one_add_norm_sq
      (μ := (volume : Measure ℝ)) (r := (2 : ℝ))
      (by simp [Module.finrank_self])
    simpa [Real.norm_eq_abs,sq_abs,Real.rpow_neg_one] using hp
  have henv := hg.mul_prod hq
  rw [← Measure.volume_eq_prod] at henv
  apply henv.mono' (partial_measurable hs.continuous).aestronglyMeasurable
  filter_upwards with z
  by_cases hz : z.1 ∈ Icc (-R) R
  · simpa [g,indicator_of_mem hz,div_eq_mul_inv] using hbound z
  · have hz' : R < |z.1| := by
      by_contra! h
      exact hz (abs_le.mp h)
    simp [g,indicator_of_notMem hz,partial_zero_x hzero z hz']

/-- Direct fibre L¹ and Fourier inversion without any bundled Schwartz space. -/
theorem quadratic_envelope_integrable :
    Integrable (fun p : ℝ => (1+p^2)⁻¹) := by
  have hp := integrable_rpow_neg_one_add_norm_sq
    (μ := (volume : Measure ℝ)) (r := (2 : ℝ))
    (by simp [Module.finrank_self])
  simpa [Real.norm_eq_abs,sq_abs,Real.rpow_neg_one] using hp

theorem partial_fibre_integrable {H : Phase → ℂ}
    (hs : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) (x : ℝ) :
    Integrable (fun p : ℝ => partialTransform H (x,p)) := by
  obtain ⟨C,hC,hb⟩ := partial_decay hs hc
  apply (quadratic_envelope_integrable.const_mul C).mono'
  · exact ((partial_measurable hs.continuous).comp_measurable (by fun_prop)).aestronglyMeasurable
  · filter_upwards with p
    simpa [div_eq_mul_inv] using hb (x,p)

theorem fibre_fourierInv_integrable {H : Phase → ℂ}
    (hs : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) (x : ℝ) :
    Integrable (𝓕⁻ (fun y : ℝ => H (x,y))) := by
  have h := (partial_fibre_integrable hs hc x).comp_mul_left' tau_pos.ne'
  convert h using 1
  ext q
  unfold partialTransform
  congr 1
  field_simp [tau_pos.ne']

theorem fibre_fourier_integrable {H : Phase → ℂ}
    (hs : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) (x : ℝ) :
    Integrable (𝓕 (fun y : ℝ => H (x,y))) := by
  have h := (fibre_fourierInv_integrable hs hc x).comp_mul_left'
    (show (-1:ℝ)≠0 by norm_num)
  convert h using 1
  ext q
  simp [Real.fourierInv_eq_fourier_neg]

theorem fibre_inverse_eq {H : Phase → ℂ}
    (hs : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) (x : ℝ) :
    𝓕 (𝓕⁻ (fun y : ℝ => H (x,y))) = (fun y : ℝ => H (x,y)) :=
  (hs.continuous.comp (by fun_prop)).fourier_fourierInv_eq
    (fibre_integrable hs.continuous hc x) (fibre_fourier_integrable hs hc x)

end InnerInterference
