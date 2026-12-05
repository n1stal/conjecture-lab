module
public import GHRAOneOriginalCapacity
public import Mathlib.Topology.Sequences
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set
open scoped Topology ENNReal Classical
variable {K : Set ℂ}

/-- True extended potential: the logarithmic kernel's value at coincidence is
minus infinity, implemented as the decreasing infimum of continuous bounded
truncations whose diagonal is exactly `-R`. Arbitrary probability laws,
including atomic ones and laws with infinite negative energy, are allowed. -/
def truncPotential (μ : Measure K) (R : ℕ) (x : K) : ℝ :=
  ∫ y, truncKernel R x y ∂μ

def extendedLogPotential (μ : Measure K) (x : K) : EReal :=
  ⨅ R : ℕ, (truncPotential μ R x : EReal)

def positiveSet (μ : Measure K) : Set K := {x | 0 < extendedLogPotential μ x}
def nonnegativeSet (μ : Measure K) : Set K := {x | 0 ≤ extendedLogPotential μ x}
def zeroSet (μ : Measure K) : Set K := {x | extendedLogPotential μ x = 0}

theorem continuous_truncKernel_row (R : ℕ) (x : K) : Continuous (truncKernel R x) :=
  (continuous_truncKernel R).comp (continuous_const.prodMk continuous_id)

theorem integrable_truncKernel_row (hK : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] (R : ℕ) (x : K) : Integrable (truncKernel R x) μ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (continuous_truncKernel_row R x).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem truncPotential_measurable (μ : Measure K) [IsProbabilityMeasure μ] (R : ℕ) :
    Measurable (truncPotential μ R) :=
  (continuous_truncKernel R).measurable.stronglyMeasurable.integral_prod_right'.measurable

theorem extendedLogPotential_measurable (μ : Measure K) [IsProbabilityMeasure μ] :
    Measurable (extendedLogPotential μ) := by
  unfold extendedLogPotential
  exact Measurable.iInf (fun R => measurable_coe_real_ereal.comp (truncPotential_measurable μ R))

theorem positiveSet_measurable (μ : Measure K) [IsProbabilityMeasure μ] :
    MeasurableSet (positiveSet μ) :=
  measurableSet_lt measurable_const (extendedLogPotential_measurable μ)

theorem nonnegativeSet_measurable (μ : Measure K) [IsProbabilityMeasure μ] :
    MeasurableSet (nonnegativeSet μ) :=
  measurableSet_le measurable_const (extendedLogPotential_measurable μ)

theorem zeroSet_measurable (μ : Measure K) [IsProbabilityMeasure μ] :
    MeasurableSet (zeroSet μ) :=
  measurableSet_eq_fun (extendedLogPotential_measurable μ) measurable_const

theorem positiveSet_subset_nonnegativeSet (μ : Measure K) : positiveSet μ ⊆ nonnegativeSet μ :=
  fun x hx => (show (0:EReal) < extendedLogPotential μ x from hx).le

theorem zeroSet_subset_nonnegativeSet (μ : Measure K) : zeroSet μ ⊆ nonnegativeSet μ :=
  fun x hx => (show extendedLogPotential μ x = 0 from hx).ge

theorem nonnegativeSet_eq_union (μ : Measure K) :
    nonnegativeSet μ = positiveSet μ ∪ zeroSet μ := by
  ext x
  change 0 ≤ extendedLogPotential μ x ↔ 0 < extendedLogPotential μ x ∨ extendedLogPotential μ x = 0
  constructor
  · intro hx
    exact (lt_or_eq_of_le hx).imp id Eq.symm
  · rintro (h|h)
    · exact h.le
    · rw [h]

theorem positiveSet_disjoint_zeroSet (μ : Measure K) : Disjoint (positiveSet μ) (zeroSet μ) := by
  rw [Set.disjoint_left]
  intro x hp hz
  change 0 < extendedLogPotential μ x at hp
  change extendedLogPotential μ x = 0 at hz
  rw [hz] at hp
  exact (lt_irrefl _ hp)

theorem truncPotential_antitone (hK : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] (x : K) : Antitone (fun R : ℕ => truncPotential μ R x) := by
  intro R S hRS
  exact integral_mono (integrable_truncKernel_row hK μ S x)
    (integrable_truncKernel_row hK μ R x) (fun y => truncKernel_antitone x y hRS)

theorem extendedLogPotential_le_trunc (μ : Measure K) (R : ℕ) (x : K) :
    extendedLogPotential μ x ≤ (truncPotential μ R x : EReal) :=
  iInf_le (fun S => (truncPotential μ S x : EReal)) R

theorem continuous_truncPotential_measure (hK : IsCompact K) (R : ℕ) (x : K) :
    Continuous (fun μ : ProbabilityMeasure K => truncPotential (μ : Measure K) R x) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : C(K, ℝ) := ⟨_, continuous_truncKernel_row R x⟩
  exact ProbabilityMeasure.continuous_integral_continuousMap f

/-- For any fixed truncated level, the potential is continuous in its anchor.
A dominated-convergence proof on the metric subtype avoids unbounded ambient
regions and does not require actual integrability of the singular kernel. -/
theorem continuous_truncPotential_anchor (hK : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] (R : ℕ) : Continuous (truncPotential μ R) := by
  apply continuous_iff_seqContinuous.2
  intro u x hu
  change Tendsto (fun n => truncPotential μ R (u n)) atTop (𝓝 (truncPotential μ R x))
  obtain ⟨B,hB,hlog,htrunc⟩ := exists_kernel_upper hK ⟨x.1,x.2⟩
  have hR0 : 0 ≤ (R : ℝ) := by positivity
  unfold truncPotential
  apply tendsto_integral_of_dominated_convergence (fun _ : K => B+(R:ℝ))
  · exact fun n => (continuous_truncKernel_row R (u n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun y => by
      have hl : -(R:ℝ) ≤ truncKernel R (u n) y := by
        rw [← Real.log_exp (-(R:ℝ))]
        exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
      have hupper := htrunc R (u n) y
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith
  · exact Eventually.of_forall fun y =>
      ((continuous_truncKernel R).comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hu

theorem nonnegativeSet_eq_iInter (μ : Measure K) :
    nonnegativeSet μ = ⋂ R : ℕ, {x | 0 ≤ truncPotential μ R x} := by
  ext x
  simp only [nonnegativeSet, extendedLogPotential, mem_setOf_eq, mem_iInter]
  constructor
  · intro hx R
    have h : (0:EReal) ≤ (truncPotential μ R x : EReal) :=
      hx.trans (iInf_le (fun S => (truncPotential μ S x : EReal)) R)
    rw [← EReal.coe_zero] at h
    exact EReal.coe_le_coe_iff.mp h
  · intro hx
    exact le_iInf fun R => by simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr (hx R)

theorem nonnegativeSet_closed (hK : IsCompact K) (μ : Measure K) [IsProbabilityMeasure μ] :
    IsClosed (nonnegativeSet μ) := by
  rw [nonnegativeSet_eq_iInter]
  exact isClosed_iInter fun R => isClosed_le continuous_const (continuous_truncPotential_anchor hK μ R)

/-- Once a particular singleton is null and its logarithmic row integrable,
the genuine extended potential equals the ordinary real Bochner integral.
No global atomlessness assumption is necessary. -/
theorem extendedLogPotential_eq_logPotential (hK : IsCompact K) (hne : K.Nonempty)
    (μ : Measure K) [IsProbabilityMeasure μ] {x : K} (hx : μ {x} = 0)
    (hi : Integrable (logKernel x) μ) :
    extendedLogPotential μ x = (logPotential μ x : EReal) := by
  obtain ⟨B,hB,hupper,htrunc⟩ := exists_kernel_upper hK hne
  have hdiag : ∀ᵐ y ∂μ, x ≠ y := by
    rw [ae_iff]
    simpa [eq_comm] using hx
  have hlim : Tendsto (fun R => truncPotential μ R x) atTop (𝓝 (logPotential μ x)) := by
    unfold truncPotential logPotential
    apply tendsto_integral_of_dominated_convergence (fun y : K => B+|logKernel x y|)
    · exact fun R => (continuous_truncKernel_row R x).aestronglyMeasurable
    · exact (integrable_const B).add hi.abs
    · intro R
      filter_upwards [hdiag] with y hy
      rw [Real.norm_eq_abs,abs_le]
      have hl := logKernel_le_truncKernel R hy
      have hu := htrunc R x y
      constructor
      · linarith [neg_abs_le (logKernel x y)]
      · linarith [abs_nonneg (logKernel x y)]
    · filter_upwards [hdiag] with y hy
      exact tendsto_const_nhds.congr' ((truncKernel_eventually_eq _ _ hy).mono (fun _ h => h.symm))
  apply iInf_eq_of_tendsto
  · intro R S hRS
    exact EReal.coe_le_coe_iff.mpr (truncPotential_antitone hK μ x hRS)
  · simpa only [Function.comp_def] using continuous_coe_real_ereal.continuousAt.tendsto.comp hlim

/-- Nonnegative true extended potential at one anchor forces that very
singleton to be null and its logarithmic row to be absolutely integrable.
It permits arbitrary atoms or negative-infinite potentials elsewhere. -/
theorem nonnegative_extended_row (hK : IsCompact K) (hne : K.Nonempty)
    (μ : Measure K) [IsProbabilityMeasure μ] {x : K} (hx : x ∈ nonnegativeSet μ) :
    μ {x} = 0 ∧ Integrable (logKernel x) μ ∧
      extendedLogPotential μ x = (logPotential μ x : EReal) := by
  obtain ⟨B,hB,hlog,htrunc⟩ := exists_kernel_upper hK hne
  let F : ℕ → K → ℝ≥0∞ := fun R y => ENNReal.ofReal (B - truncKernel R x y)
  let G : K → ℝ≥0∞ := fun y => ⨆ R : ℕ, F R y
  have hF (R : ℕ) : Measurable (F R) :=
    (measurable_const.sub (continuous_truncKernel_row R x).measurable).ennreal_ofReal
  have hG : Measurable G := Measurable.iSup hF
  have hmono : Monotone F := fun R S h y =>
    ENNReal.ofReal_le_ofReal (sub_le_sub_left (truncKernel_antitone x y h) _)
  have hnonneg (R : ℕ) (y : K) : 0 ≤ B-truncKernel R x y :=
    sub_nonneg.mpr (htrunc R x y)
  have hFR (R : ℕ) : (∫⁻ y, F R y ∂μ) ≤ ENNReal.ofReal B := by
    have hiB : Integrable (fun y : K => B-truncKernel R x y) μ :=
      (integrable_const B).sub (integrable_truncKernel_row hK μ R x)
    have hR : 0 ≤ truncPotential μ R x := by
      have h := (show 0 ≤ extendedLogPotential μ x from hx).trans
        (extendedLogPotential_le_trunc μ R x)
      exact EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_zero] using h)
    dsimp only [F]
    rw [← ofReal_integral_eq_lintegral_ofReal hiB (Eventually.of_forall (hnonneg R))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub (integrable_const B) (integrable_truncKernel_row hK μ R x),
      integral_const, probReal_univ, one_smul]
    exact sub_le_self B hR
  have hGL : (∫⁻ y, G y ∂μ) ≤ ENNReal.ofReal B := by
    unfold G
    rw [lintegral_iSup hF hmono]
    exact iSup_le hFR
  have hGfinite : (∫⁻ y, G y ∂μ) ≠ ∞ :=
    (lt_of_le_of_lt hGL ENNReal.ofReal_lt_top).ne
  have hGae : ∀ᵐ y ∂μ, G y < ∞ := ae_lt_top hG hGfinite
  have hdiag : ∀ᵐ y ∂μ, x ≠ y := by
    filter_upwards [hGae] with y hg
    intro heq
    obtain ⟨R,hR⟩ := exists_nat_gt (G y).toReal
    have H : ENNReal.ofReal (B+(R:ℝ)) ≤ G y := by
      calc
        ENNReal.ofReal (B+(R:ℝ)) = F R y := by
          simp [F, heq, truncKernel_diag, sub_neg_eq_add]
        _ ≤ G y := le_iSup (fun S => F S y) R
    have hreal := ENNReal.toReal_mono hg.ne H
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    linarith
  have hnull : μ {x} = 0 := by
    have h := ae_iff.mp hdiag
    simpa [eq_comm] using h
  have hGeq : ∀ᵐ y ∂μ, G y = ENNReal.ofReal (B - logKernel x y) := by
    filter_upwards [hdiag] with y hy
    apply le_antisymm
    · apply iSup_le
      intro R
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (logKernel_le_truncKernel R hy) _)
    · obtain ⟨R,hR⟩ := eventually_atTop.mp (truncKernel_eventually_eq x y hy)
      calc
        ENNReal.ofReal (B-logKernel x y) = F R y := by
          change ENNReal.ofReal (B-logKernel x y) = ENNReal.ofReal (B-truncKernel R x y)
          rw [hR R le_rfl]
        _ ≤ G y := le_iSup (fun S => F S y) R
  have hGint := integrable_toReal_of_lintegral_ne_top hG.aemeasurable hGfinite
  have hint : Integrable (logKernel x) μ := by
    apply ((integrable_const B).sub hGint).congr
    filter_upwards [hGeq] with y hy
    change B-(G y).toReal = logKernel x y
    rw [hy, ENNReal.toReal_ofReal (sub_nonneg.mpr (hlog x y))]
    ring
  exact ⟨hnull,hint,extendedLogPotential_eq_logPotential hK hne μ hnull hint⟩

theorem nonnegative_extended_row_abs_le (hK : IsCompact K) (hne : K.Nonempty)
    (μ : Measure K) [IsProbabilityMeasure μ] {x : K} (hx : x ∈ nonnegativeSet μ)
    {B : ℝ} (hB : 0 ≤ B) (hlog : ∀ x y : K, logKernel x y ≤ B) :
    (∫ y, |logKernel x y| ∂μ) ≤ 2*B := by
  obtain ⟨hnull,hi,heq⟩ := nonnegative_extended_row hK hne μ hx
  have hpot : 0 ≤ logPotential μ x := by
    change 0 ≤ extendedLogPotential μ x at hx
    rw [heq,← EReal.coe_zero] at hx
    exact EReal.coe_le_coe_iff.mp hx
  calc
    _ ≤ ∫ y, 2*B-logKernel x y ∂μ := by
      apply integral_mono hi.abs ((integrable_const _).sub hi)
      intro y
      change |logKernel x y| ≤ 2*B-logKernel x y
      rw [abs_le]
      constructor <;> linarith [hlog x y]
    _ = 2*B-logPotential μ x := by
      unfold logPotential
      rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]
    _ ≤ 2*B := sub_le_self _ hpot

#print axioms nonnegative_extended_row
#print axioms nonnegativeSet_closed
end GHRAOne
