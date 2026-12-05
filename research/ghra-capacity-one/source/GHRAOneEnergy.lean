module
public import GHRAOneBase
public import GHRAOneFrullani
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Push

@[expose] public section
noncomputable section
namespace GHRAOne
open Set MeasureTheory Filter Finset
open scoped Classical BigOperators Topology ENNReal InnerProductSpace
variable {K : Set ℂ}

private def coord (i : Fin 2) : C(K,ℝ) :=
  if i = 0 then ⟨fun x => (x:ℂ).re, Complex.continuous_re.comp continuous_subtype_val⟩
  else ⟨fun x => (x:ℂ).im, Complex.continuous_im.comp continuous_subtype_val⟩

private lemma coord_zero (x : K) : coord 0 x = (x:ℂ).re := by simp [coord]
private lemma coord_one (x : K) : coord 1 x = (x:ℂ).im := by simp [coord]

private lemma int_mul_cont [CompactSpace K] (μ : Measure K) {g : K → ℝ}
    (hg : Integrable g μ) (f : C(K,ℝ)) : Integrable (fun x => g x * f x) μ := by
  exact hg.mul_bdd f.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => f.norm_coe_le_norm x)

/-- Coordinate-monomial moments separate all real L² densities on compact planar sets. -/
private theorem monomial_moments_separate (hK : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] (g : K → ℝ) (hg : MemLp g 2 μ)
    (hm : ∀ i j : ℕ, (∫ x, g x * (x:ℂ).re^i * (x:ℂ).im^j ∂μ) = 0) :
    g =ᵐ[μ] 0 := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ev : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] C(K,ℝ) := MvPolynomial.aeval coord
  let P : Subalgebra ℝ C(K,ℝ) := ev.range
  have hsep : P.SeparatesPoints := by
    intro x y hxy
    by_cases h : (x:ℂ).re = (y:ℂ).re
    · have hi : (x:ℂ).im ≠ (y:ℂ).im := by
        intro hi
        exact hxy (Subtype.ext (Complex.ext h hi))
      refine ⟨(coord 1 : K→ℝ), ⟨coord 1, ?_, rfl⟩, ?_⟩
      · exact ⟨MvPolynomial.X 1, MvPolynomial.aeval_X coord 1⟩
      · simpa only [coord_one] using hi
    · refine ⟨(coord 0 : K→ℝ), ⟨coord 0, ?_, rfl⟩, ?_⟩
      · exact ⟨MvPolynomial.X 0, MvPolynomial.aeval_X coord 0⟩
      · simpa only [coord_zero] using h
  have hg1 : Integrable g μ := hg.integrable (by norm_num)
  have hpoly (p : MvPolynomial (Fin 2) ℝ) :
      (∫ x, g x * ev p x ∂μ) = 0 := by
    induction p using MvPolynomial.induction_on' with
    | monomial d c =>
      have he : ∀ x : K, g x * ev (MvPolynomial.monomial d c) x =
          c * (g x * (x:ℂ).re^(d 0) * (x:ℂ).im^(d 1)) := by
        intro x
        dsimp [ev]
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply,
          algebraMap_apply, coord_zero, coord_one, smul_eq_mul, mul_one]
        ring
      simp_rw [he, integral_const_mul, hm, mul_zero]
    | add p q hp hq =>
      simp only [map_add, ContinuousMap.add_apply, mul_add]
      rw [integral_add (int_mul_cont μ hg1 (ev p)) (int_mul_cont μ hg1 (ev q)), hp, hq, add_zero]
  let X : Lp ℝ 2 μ := hg.toLp g
  let U : C(K,ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  have hin (f : C(K,ℝ)) : ⟪X,U f⟫_ℝ = ∫ x, g x * f x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, ContinuousMap.coeFn_toLp (𝕜:=ℝ) (p:=2) μ f] with x hx hy
    change X x = g x at hx
    change U f x = f x at hy
    rw [Real.inner_apply, hx, hy]
  let Q : Set C(K,ℝ) := {f | ⟪X,U f⟫_ℝ = 0}
  have hcQ : IsClosed Q := isClosed_eq (continuous_const.inner U.continuous) continuous_const
  have hPQ : (P : Set C(K,ℝ)) ⊆ Q := by
    rintro f ⟨p,rfl⟩
    change ⟪X,U (ev p)⟫_ℝ = 0
    rw [hin, hpoly]
  have hall (f : C(K,ℝ)) : ⟪X,U f⟫_ℝ = 0 := by
    have hf := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints P hsep f
    change f ∈ closure (P : Set C(K,ℝ)) at hf
    exact closure_minimal hPQ hcQ hf
  let V : Set (Lp ℝ 2 μ) := {Y | ⟪X,Y⟫_ℝ = 0}
  have hcV : IsClosed V := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hUV : Set.range U ⊆ V := by rintro Y ⟨f,rfl⟩; exact hall f
  have hU : DenseRange U := ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
  have hXV : X ∈ V := closure_minimal hUV hcV (by rw [hU.closure_range]; trivial)
  have h0 : X = 0 := (inner_self_eq_zero (𝕜:=ℝ)).mp hXV
  have hX0 : (X : K→ℝ) =ᵐ[μ] 0 := by
    rw [h0]
    exact Lp.coeFn_zero ℝ 2 μ
  exact hg.coeFn_toLp.symm.trans hX0

private def gaussWeight (t : ℝ) (x : K) : ℝ := Real.exp (-t * ‖(x:ℂ)‖^2)

private lemma continuous_gaussWeight (t : ℝ) : Continuous (gaussWeight (K:=K) t) := by
  unfold gaussWeight
  fun_prop

private lemma gaussWeight_nonneg (t : ℝ) (x : K) : 0 ≤ gaussWeight t x := (Real.exp_pos _).le
private lemma gaussWeight_le_one {t : ℝ} (ht : 0 ≤ t) (x : K) : gaussWeight t x ≤ 1 := by
  unfold gaussWeight
  apply Real.exp_le_one_iff.mpr
  rw [neg_mul]
  exact neg_nonpos.mpr (by positivity)

private def expSeriesPartial (n : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, z^j / (j.factorial:ℝ)

private lemma expSeries_eq (z : ℝ) : (∑' j : ℕ, z^j/(j.factorial:ℝ)) = Real.exp z := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma expSeriesPartial_limit (z : ℝ) :
    Tendsto (fun n => expSeriesPartial n z) atTop (𝓝 (Real.exp z)) := by
  rw [← expSeries_eq]
  exact (Real.summable_pow_div_factorial z).hasSum.tendsto_sum_nat

private lemma expSeriesPartial_bound (n : ℕ) (z : ℝ) :
    |expSeriesPartial n z| ≤ Real.exp |z| := by
  unfold expSeriesPartial
  calc
    _ ≤ ∑ j ∈ Finset.range n, |z^j/(j.factorial:ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range n, |z|^j/(j.factorial:ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hf : (0:ℝ) ≤ (j.factorial:ℝ) := Nat.cast_nonneg _
      exact (abs_div (z^j) (j.factorial:ℝ)).trans
        (congrArg₂ (· / ·) (abs_pow z j) (abs_of_nonneg hf))
    _ ≤ ∑' j : ℕ, |z|^j/(j.factorial:ℝ) :=
      (Real.summable_pow_div_factorial |z|).sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := expSeries_eq _

private def gaussianPair (t : ℝ) (xy : K × K) : ℝ :=
  Real.exp (-t * dist xy.1 xy.2 ^ 2)
private def gaussianEnergy (μ : Measure K) (g : K → ℝ) (t : ℝ) : ℝ :=
  ∫ xy : K × K, gaussianPair t xy * g xy.1 * g xy.2 ∂(μ.prod μ)
private def crossRe (t : ℝ) (xy : K × K) : ℝ :=
  2*t*(xy.1:ℂ).re*(xy.2:ℂ).re
private def crossIm (t : ℝ) (xy : K × K) : ℝ :=
  2*t*(xy.1:ℂ).im*(xy.2:ℂ).im

private lemma gaussian_factor (t : ℝ) (xy : K × K) :
    gaussianPair t xy = gaussWeight t xy.1 * gaussWeight t xy.2 *
      Real.exp (crossRe t xy) * Real.exp (crossIm t xy) := by
  rcases xy with ⟨x,y⟩
  unfold gaussianPair gaussWeight crossRe crossIm
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  change -t*dist (x:ℂ) (y:ℂ)^2 = _
  rw [dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private lemma continuous_crossRe (t : ℝ) : Continuous (crossRe (K:=K) t) := by
  unfold crossRe
  fun_prop
private lemma continuous_crossIm (t : ℝ) : Continuous (crossIm (K:=K) t) := by
  unfold crossIm
  fun_prop
private lemma continuous_gaussianPair (t : ℝ) : Continuous (gaussianPair (K:=K) t) := by
  unfold gaussianPair
  fun_prop

private def monoMap (i j : ℕ) : C(K,ℝ) := coord 0 ^ i * coord 1 ^ j
private lemma monoMap_apply (i j : ℕ) (x : K) :
    monoMap i j x = (x:ℂ).re^i * (x:ℂ).im^j := by
  simp [monoMap, coord_zero, coord_one]

private def gaussianMoment (μ : Measure K) (h : K → ℝ) (i j : ℕ) : ℝ :=
  ∫ x, h x * (x:ℂ).re^i * (x:ℂ).im^j ∂μ
private def gaussianCoef (t : ℝ) (i j : ℕ) : ℝ :=
  ((2*t)^i/(i.factorial:ℝ))*((2*t)^j/(j.factorial:ℝ))
private def gaussPartial (t : ℝ) (h : K→ℝ) (n : ℕ) (xy : K×K) : ℝ :=
  expSeriesPartial n (crossRe t xy) * expSeriesPartial n (crossIm t xy) *
    h xy.1 * h xy.2

private lemma gaussPartial_expand (t : ℝ) (h : K→ℝ) (n : ℕ) (xy : K×K) :
    gaussPartial t h n xy = ∑ i∈Finset.range n, ∑ j∈Finset.range n,
      gaussianCoef t i j *
      ((h xy.1 * (xy.1:ℂ).re^i * (xy.1:ℂ).im^j) *
       (h xy.2 * (xy.2:ℂ).re^i * (xy.2:ℂ).im^j)) := by
  unfold gaussPartial expSeriesPartial
  rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [crossRe, crossIm, gaussianCoef, mul_pow]
  ring

private lemma gaussPartial_integral [CompactSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
    (h : K→ℝ) (hh : Integrable h μ) (t : ℝ) (n : ℕ) :
    (∫ xy : K×K, gaussPartial t h n xy ∂(μ.prod μ)) =
      ∑ i∈Finset.range n, ∑ j∈Finset.range n,
        gaussianCoef t i j * (gaussianMoment μ h i j)^2 := by
  let F := fun (i j:ℕ) (x:K) => h x * (x:ℂ).re^i * (x:ℂ).im^j
  have hF (i j:ℕ) : Integrable (F i j) μ := by
    have h0 := int_mul_cont μ hh (monoMap i j)
    convert h0 using 1
    funext x
    rw [monoMap_apply]
    dsimp [F]
    ring
  have hprod (i j:ℕ) : Integrable (fun xy:K×K =>
      gaussianCoef t i j * (F i j xy.1 * F i j xy.2)) (μ.prod μ) :=
    ((hF i j).mul_prod (hF i j)).const_mul _
  simp_rw [gaussPartial_expand]
  rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj => hprod i j))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j hj => hprod i j)]
  apply Finset.sum_congr rfl
  intro j hj
  change (∫ xy : K×K, gaussianCoef t i j * (F i j xy.1 * F i j xy.2) ∂(μ.prod μ)) = _
  rw [integral_const_mul, integral_prod_mul] <;> simp [F, gaussianMoment, pow_two]

/-- The Gaussian kernel is strictly positive on every nonzero real L² density.
The proof is the actual uniformly bounded exponential moment expansion. -/
private theorem gaussian_energy_pos (hK : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] (g : K→ℝ) (hg : MemLp g 2 μ)
    (hnz : ¬ g =ᵐ[μ] 0) (t : ℝ) (ht : 0<t) :
    0 < gaussianEnergy μ g t := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let h : K→ℝ := fun x => g x * gaussWeight t x
  have hh : MemLp h 2 μ := by
    apply hg.of_le (hg.aestronglyMeasurable.mul (continuous_gaussWeight t).aestronglyMeasurable)
    filter_upwards with x
    dsimp [h]
    rw [abs_mul, abs_of_nonneg (gaussWeight_nonneg _ _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (gaussWeight_le_one ht.le x)
  have hhn : ¬ h =ᵐ[μ] 0 := by
    intro hz
    apply hnz
    filter_upwards [hz] with x hx
    have hx' : g x * gaussWeight t x = 0 := hx
    exact (mul_eq_zero.mp hx').resolve_right (Real.exp_pos _).ne'
  have hm : ∃ i j : ℕ, gaussianMoment μ h i j ≠ 0 := by
    by_contra! hz
    exact hhn (monomial_moments_separate hK μ h hh hz)
  obtain ⟨i,j,hij⟩ := hm
  have hint : Integrable h μ := hh.integrable (by norm_num)
  have hp : Integrable (fun xy:K×K => h xy.1 * h xy.2) (μ.prod μ) := hint.mul_prod hint
  let R : C(K×K,ℝ) := ⟨crossRe t, continuous_crossRe t⟩
  let I : C(K×K,ℝ) := ⟨crossIm t, continuous_crossIm t⟩
  let B := Real.exp ‖R‖ * Real.exp ‖I‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb (xy:K×K) (n:ℕ) : ‖gaussPartial t h n xy‖ ≤
      B * ‖h xy.1 * h xy.2‖ := by
    have hR := expSeriesPartial_bound n (crossRe t xy)
    have hI := expSeriesPartial_bound n (crossIm t xy)
    have hr : |crossRe t xy| ≤ ‖R‖ := by
      change |R xy| ≤ ‖R‖
      simpa only [Real.norm_eq_abs] using R.norm_coe_le_norm xy
    have hi : |crossIm t xy| ≤ ‖I‖ := by
      change |I xy| ≤ ‖I‖
      simpa only [Real.norm_eq_abs] using I.norm_coe_le_norm xy
    simp only [gaussPartial, norm_mul, Real.norm_eq_abs]
    have h1 := mul_le_mul (hR.trans (Real.exp_le_exp.mpr hr))
      (hI.trans (Real.exp_le_exp.mpr hi)) (abs_nonneg _) (Real.exp_pos _).le
    calc
      _ ≤ B * |h xy.1| * |h xy.2| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by simp [abs_mul, mul_assoc]
  have hmF (n:ℕ) : AEStronglyMeasurable (gaussPartial t h n) (μ.prod μ) := by
    have hP : Continuous (fun xy:K×K =>
        expSeriesPartial n (crossRe t xy)*expSeriesPartial n (crossIm t xy)) := by
      unfold expSeriesPartial crossRe crossIm
      fun_prop
    exact (hP.aestronglyMeasurable.mul hh.aestronglyMeasurable.comp_fst).mul
      hh.aestronglyMeasurable.comp_snd
  have hlim (xy:K×K) : Tendsto (fun n => gaussPartial t h n xy) atTop
      (𝓝 (gaussianPair t xy * g xy.1 * g xy.2)) := by
    have H := ((expSeriesPartial_limit (crossRe t xy)).mul
      (expSeriesPartial_limit (crossIm t xy))).mul_const (h xy.1)
    have HH := H.mul_const (h xy.2)
    have he : gaussianPair t xy * g xy.1 * g xy.2 =
        Real.exp (crossRe t xy) * Real.exp (crossIm t xy) * h xy.1 * h xy.2 := by
      rw [gaussian_factor]
      dsimp [h]
      ring
    rw [he]
    exact HH
  have hconv := tendsto_integral_of_dominated_convergence
    (fun xy:K×K => B * ‖h xy.1*h xy.2‖) hmF
    (hp.norm.const_mul B) (fun n => ae_of_all _ fun xy => hb xy n)
    (ae_of_all _ hlim)
  have hconst : 0 < gaussianCoef t i j * (gaussianMoment μ h i j)^2 := by
    unfold gaussianCoef
    exact mul_pos (by positivity) (sq_pos_of_ne_zero hij)
  have hge : ∀ᶠ n : ℕ in atTop, gaussianCoef t i j * (gaussianMoment μ h i j)^2 ≤
      ∫ xy:K×K, gaussPartial t h n xy ∂(μ.prod μ) := by
    filter_upwards [eventually_ge_atTop (max (i+1) (j+1))] with n hn
    rw [gaussPartial_integral μ h hint t n]
    have hi0 : i+1≤n := (le_max_left _ _).trans hn
    have hj0 : j+1≤n := (le_max_right _ _).trans hn
    have hi : i∈Finset.range n := Finset.mem_range.mpr (by omega)
    have hj : j∈Finset.range n := Finset.mem_range.mpr (by omega)
    have hnon (a b:ℕ) : 0 ≤ gaussianCoef t a b * (gaussianMoment μ h a b)^2 := by
      unfold gaussianCoef
      positivity
    exact (Finset.single_le_sum (fun b _ => hnon i b) hj).trans
      (Finset.single_le_sum (fun a _ => sum_nonneg fun b _ => hnon a b) hi)
  exact hconst.trans_le (ge_of_tendsto hconv hge)

private lemma diag_null (μ : Measure K) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ xy : K×K ∂(μ.prod μ), xy.1 ≠ xy.2 := by
  apply (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).2
  exact ae_of_all _ fun x => (μ.ae_ne x).mono fun y hy => Ne.symm hy

/-- Strict signed logarithmic energy on the actual planar compact set.
No finite-energy hypothesis beyond literal absolute integrability of
the displayed density-weighted kernel, and no external positivity hypothesis. -/
theorem strict_signed_log_energy (hK : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (g : K → ℝ) (hg : MemLp g 2 μ)
    (hmean : (∫ x, g x ∂μ) = 0)
    (habs : Integrable (fun xy : K × K => logKernel xy.1 xy.2 * g xy.1 * g xy.2) (μ.prod μ))
    (hnz : ¬ g =ᵐ[μ] 0) :
    (∫ xy : K × K, logKernel xy.1 xy.2 * g xy.1 * g xy.2 ∂(μ.prod μ)) < 0 := by
  classical
  let π := μ.prod μ
  let τ : Measure ℝ := volume.restrict (Ioi 0)
  let F : (K×K)×ℝ → ℝ := fun z =>
    frullaniKernel (dist z.1.1 z.1.2) z.2 * (g z.1.1 * g z.1.2)
  have hg1 : Integrable g μ := hg.integrable (by norm_num)
  have hgg : Integrable (fun xy:K×K => g xy.1*g xy.2) π := hg1.mul_prod hg1
  have hmeasK : Measurable (fun z:(K×K)×ℝ => frullaniKernel (dist z.1.1 z.1.2) z.2) :=
    measurable_frullaniKernel.comp
      (show Measurable (fun z:(K×K)×ℝ => (dist z.1.1 z.1.2,z.2)) from by fun_prop)
  have hmF : AEStronglyMeasurable F (π.prod τ) := by
    exact hmeasK.aestronglyMeasurable.mul hgg.aestronglyMeasurable.comp_fst
  have hoff := diag_null μ
  have hFi : Integrable F (π.prod τ) := by
    apply (integrable_prod_iff hmF).mpr
    constructor
    · filter_upwards [hoff] with xy hxy
      change Integrable (fun t => frullaniKernel (dist xy.1 xy.2) t *
        (g xy.1*g xy.2)) (volume.restrict (Ioi 0))
      exact (frullani_kernel_abs (dist xy.1 xy.2) (dist_pos.mpr hxy)).1.mul_const _
    · have hrow : (fun xy:K×K => ∫ t, ‖F (xy,t)‖ ∂τ) =ᵐ[π]
          fun xy => 2*‖logKernel xy.1 xy.2 * g xy.1 * g xy.2‖ := by
        filter_upwards [hoff] with xy hxy
        have hh := (frullani_kernel_abs (dist xy.1 xy.2) (dist_pos.mpr hxy)).2.2
        change (∫ t, ‖frullaniKernel (dist xy.1 xy.2) t * (g xy.1*g xy.2)‖ ∂τ) = _
        simp only [norm_mul, Real.norm_eq_abs, abs_mul]
        rw [integral_mul_const]
        change (∫ t in Ioi 0, |frullaniKernel (dist xy.1 xy.2) t|) * (|g xy.1| * |g xy.2|) = _
        rw [hh, logKernel]
        ring
      exact (habs.norm.const_mul 2).congr hrow.symm
  have hleft : (∫ xy:K×K, ∫ t, F (xy,t) ∂τ ∂π) =
      2*(∫ xy:K×K, logKernel xy.1 xy.2 * g xy.1 * g xy.2 ∂π) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hoff] with xy hxy
    change (∫ t, frullaniKernel (dist xy.1 xy.2) t * (g xy.1*g xy.2) ∂τ) = _
    rw [integral_mul_const]
    change (∫ t in Ioi 0, frullaniKernel (dist xy.1 xy.2) t)*(g xy.1*g xy.2) = _
    rw [(frullani_kernel_abs _ (dist_pos.mpr hxy)).2.1, logKernel]
    ring
  have hright (t:ℝ) (ht:0<t) :
      (∫ xy:K×K, F (xy,t) ∂π) = -(gaussianEnergy μ g t)/t := by
    have hG : Integrable (fun xy:K×K => gaussianPair t xy * (g xy.1*g xy.2)) π := by
      apply hgg.bdd_mul (continuous_gaussianPair t).aestronglyMeasurable
      filter_upwards with xy
      unfold gaussianPair
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      rw [neg_mul]
      exact neg_nonpos.mpr (by positivity)
    have he : ∀ xy:K×K, F (xy,t) =
        (Real.exp (-t) * (g xy.1*g xy.2) -
          gaussianPair t xy * (g xy.1*g xy.2))/t := by
      intro xy
      unfold F frullaniKernel gaussianPair
      rw [show -(dist xy.1 xy.2 ^ 2)*t = -t*dist xy.1 xy.2^2 by ring]
      ring
    simp_rw [he, div_eq_mul_inv]
    rw [integral_mul_const, integral_sub (hgg.const_mul _) hG,
      integral_const_mul, integral_prod_mul, hmean, zero_mul, mul_zero, zero_sub]
    have hgE : (∫ xy:K×K, gaussianPair t xy * (g xy.1*g xy.2) ∂π) = gaussianEnergy μ g t := by
      unfold gaussianEnergy
      simp only [mul_assoc, π]
    rw [hgE]
  have hrightAE : (fun t => ∫ xy:K×K, F (xy,t) ∂π) =ᵐ[τ]
      fun t => -(gaussianEnergy μ g t)/t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hright t ht
  have hrightInt : Integrable (fun t => -(gaussianEnergy μ g t)/t) τ :=
    hFi.integral_prod_right.congr hrightAE
  have hnonpos : (fun t => -(gaussianEnergy μ g t)/t) ≤ᵐ[τ] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (gaussian_energy_pos hK μ g hg hnz t ht).le) ht.le
  have hstrict : ¬ (fun t => -(gaussianEnergy μ g t)/t) =ᵐ[τ] 0 := by
    intro hz
    have he : ∀ᵐ t ∂τ, False := by
      filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with t ht0 ht
      have hlt := div_neg_of_neg_of_pos (neg_lt_zero.mpr (gaussian_energy_pos hK μ g hg hnz t ht)) ht
      exact hlt.ne ht0
    have hτ : τ univ ≠ 0 := by simp [τ]
    exact hτ (by simpa [ae_iff] using he)
  have hneg : (∫ t, -(gaussianEnergy μ g t)/t ∂τ) < 0 := by
    have hle : (∫ t, -(gaussianEnergy μ g t)/t ∂τ) ≤ 0 := integral_nonpos_of_ae hnonpos
    refine lt_of_le_of_ne hle ?_
    intro he
    have hzero : (fun t => - (-(gaussianEnergy μ g t)/t)) =ᵐ[τ] 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae
        (hnonpos.mono fun _ h => neg_nonneg.mpr h) hrightInt.neg).1
      rw [integral_neg, he, neg_zero]
    exact hstrict (hzero.mono fun _ h => neg_eq_zero.mp h)
  have heq := (integral_prod F hFi).symm.trans (integral_prod_symm F hFi)
  rw [hleft, integral_congr_ae hrightAE] at heq
  change (∫ xy:K×K, logKernel xy.1 xy.2 * g xy.1 * g xy.2 ∂π) < 0
  linarith

#print axioms strict_signed_log_energy
end GHRAOne
