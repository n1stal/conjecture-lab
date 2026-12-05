module
public import GHRAEntropyBase

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set
open scoped Topology ENNReal Classical
variable {K : Set ℂ}

/-- A true finite lower bound on one extended log row forces the singular
singleton to be null and the ordinary real kernel row to be integrable.
This is the arbitrary finite-floor version of the verified nonnegative-row proof. -/
theorem finite_extended_row (hK : IsCompact K) (hne : K.Nonempty)
    (μ : Measure K) [IsProbabilityMeasure μ] {x : K} {L : ℝ} (hx : (L:EReal) ≤ extendedLogPotential μ x) :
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
  have hFR (R : ℕ) : (∫⁻ y, F R y ∂μ) ≤ ENNReal.ofReal (B-L) := by
    have hiB : Integrable (fun y : K => B-truncKernel R x y) μ :=
      (integrable_const B).sub (integrable_truncKernel_row hK μ R x)
    have hR : L ≤ truncPotential μ R x :=
      EReal.coe_le_coe_iff.mp (hx.trans (extendedLogPotential_le_trunc μ R x))
    dsimp only [F]
    rw [← ofReal_integral_eq_lintegral_ofReal hiB (Eventually.of_forall (hnonneg R))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub (integrable_const B) (integrable_truncKernel_row hK μ R x),
      integral_const, probReal_univ, one_smul]
    exact sub_le_sub_left hR B
  have hGL : (∫⁻ y, G y ∂μ) ≤ ENNReal.ofReal (B-L) := by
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


theorem finite_extended_row_abs_le (hK : IsCompact K) (hne : K.Nonempty)
    (μ : Measure K) [IsProbabilityMeasure μ] {x : K} {L B : ℝ} (hx : (L:EReal) ≤ extendedLogPotential μ x) (hB : 0 ≤ B) (hlog : ∀ x y : K, logKernel x y ≤ B) :
    (∫ y, |logKernel x y| ∂μ) ≤ 2*B-L := by
  obtain ⟨hnull,hi,heq⟩ := finite_extended_row hK hne μ hx
  have hpot : L ≤ logPotential μ x := by
    rw [heq] at hx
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
    _ ≤ 2*B-L := sub_le_sub_left hpot _


/-- Arbitrary finite lower floor for every true truncated energy. -/
theorem finite_log_of_trunc_ge (hK : IsCompact K) (hne : K.Nonempty)
    (μ : Measure K) [IsProbabilityMeasure μ]
    {L:ℝ} (hE : ∀ R : ℕ, L ≤ truncEnergy μ R) :
    NullSingletonClass μ ∧
      Integrable (fun xy : K×K => logKernel xy.1 xy.2) (μ.prod μ) ∧
      L ≤ logEnergy μ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨B,hB,hlog,htrunc⟩ := exists_kernel_upper hK hne
  let M := μ.prod μ
  let F : ℕ → K×K → ℝ≥0∞ := fun R xy => ENNReal.ofReal (B - truncKernel R xy.1 xy.2)
  let G : K×K → ℝ≥0∞ := fun xy => ⨆ R : ℕ, F R xy
  have hF (R : ℕ) : Measurable (F R) :=
    (measurable_const.sub (continuous_truncKernel R).measurable).ennreal_ofReal
  have hG : Measurable G := Measurable.iSup hF
  have hmono : Monotone F := by
    intro R S h xy
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (truncKernel_antitone xy.1 xy.2 h) _)
  have hnonneg (R : ℕ) (xy : K×K) : 0 ≤ B-truncKernel R xy.1 xy.2 :=
    sub_nonneg.mpr (htrunc R _ _)
  have hTR (R : ℕ) : Integrable (fun xy : K×K => truncKernel R xy.1 xy.2) M :=
    (continuous_truncKernel R).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFR (R : ℕ) : (∫⁻ xy, F R xy ∂M) ≤ ENNReal.ofReal (B-L) := by
    have hiB : Integrable (fun xy : K×K => B-truncKernel R xy.1 xy.2) M :=
      (integrable_const B).sub (hTR R)
    dsimp only [F]
    rw [← ofReal_integral_eq_lintegral_ofReal hiB
      (Eventually.of_forall (hnonneg R))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub (integrable_const B) (hTR R), integral_const, probReal_univ, one_smul]
    exact sub_le_sub_left (hE R) B
  have hGL : (∫⁻ xy, G xy ∂M) ≤ ENNReal.ofReal (B-L) := by
    unfold G
    rw [lintegral_iSup hF hmono]
    exact iSup_le hFR
  have hGfinite : (∫⁻ xy, G xy ∂M) ≠ ∞ :=
    ((lt_of_le_of_lt hGL ENNReal.ofReal_lt_top)).ne
  have hGae : ∀ᵐ xy ∂M, G xy < ∞ := ae_lt_top hG hGfinite
  have hdiag : ∀ᵐ xy ∂M, xy.1 ≠ xy.2 := by
    filter_upwards [hGae] with xy hg
    intro heq
    obtain ⟨R,hR⟩ := exists_nat_gt (G xy).toReal
    have H : ENNReal.ofReal (B+(R:ℝ)) ≤ G xy := by
      calc
        ENNReal.ofReal (B+(R:ℝ)) = F R xy := by
          simp [F, heq, truncKernel_diag, sub_neg_eq_add]
        _ ≤ G xy := le_iSup (fun R => F R xy) R
    have hreal := ENNReal.toReal_mono hg.ne H
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    linarith
  have hnull : NullSingletonClass μ := by
    constructor
    intro x
    have hd : M {xy : K×K | xy.1 = xy.2} = 0 := by
      simpa only [ne_eq, not_not] using ae_iff.mp hdiag
    have hh : μ {x} * μ {x} ≤ 0 := by
      rw [← Measure.prod_prod]
      exact hd ▸ measure_mono (show {x} ×ˢ {x} ⊆ {xy : K×K | xy.1 = xy.2} by
        rintro ⟨a,b⟩ ⟨ha,hb⟩
        simp only [Set.mem_singleton_iff] at ha hb
        exact ha.trans hb.symm)
    exact (mul_eq_zero.mp (le_antisymm hh bot_le)).elim id id
  letI : NullSingletonClass μ := hnull
  have hGeq : ∀ᵐ xy ∂M, G xy = ENNReal.ofReal (B - logKernel xy.1 xy.2) := by
    filter_upwards [hdiag] with xy hxy
    apply le_antisymm
    · apply iSup_le
      intro R
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (logKernel_le_truncKernel R hxy) _)
    · obtain ⟨R,hR⟩ := eventually_atTop.mp (truncKernel_eventually_eq _ _ hxy)
      calc
        ENNReal.ofReal (B-logKernel xy.1 xy.2) = F R xy := by
          change ENNReal.ofReal (B-logKernel xy.1 xy.2) =
            ENNReal.ofReal (B-truncKernel R xy.1 xy.2)
          rw [hR R le_rfl]
        _ ≤ G xy := le_iSup (fun R => F R xy) R
  have hGint := integrable_toReal_of_lintegral_ne_top hG.aemeasurable hGfinite
  have hint : Integrable (fun xy : K×K => logKernel xy.1 xy.2) M := by
    apply ((integrable_const B).sub hGint).congr
    filter_upwards [hGeq] with xy heq
    change B-(G xy).toReal = logKernel xy.1 xy.2
    rw [heq, ENNReal.toReal_ofReal (sub_nonneg.mpr (hlog _ _))]
    ring
  have hlim : Tendsto (fun R => truncEnergy μ R) atTop (𝓝 (logEnergy μ)) := by
    unfold truncEnergy logEnergy
    apply tendsto_integral_of_dominated_convergence
      (fun xy : K×K => B + |logKernel xy.1 xy.2|)
    · exact fun R => (continuous_truncKernel R).aestronglyMeasurable
    · exact (integrable_const B).add hint.abs
    · intro R
      filter_upwards [hdiag] with xy hxy
      rw [Real.norm_eq_abs, abs_le]
      have hl := logKernel_le_truncKernel R hxy
      have hu := htrunc R xy.1 xy.2
      constructor
      · linarith [neg_abs_le (logKernel xy.1 xy.2)]
      · linarith [abs_nonneg (logKernel xy.1 xy.2)]
    · filter_upwards [hdiag] with xy hxy
      exact tendsto_const_nhds.congr' ((truncKernel_eventually_eq _ _ hxy).mono (fun _ h => h.symm))
  exact ⟨hnull,hint,ge_of_tendsto hlim (Eventually.of_forall hE)⟩

/-- Mixed product integrability from uniform absolute integrable rows,
against a possibly different (including atomic) finite law. -/
theorem mixed_integrable_of_rows (μ ν : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B:ℝ} (hr : ∀ᵐ x ∂ν, Integrable (logKernel x) μ ∧
      (∫ y, |logKernel x y| ∂μ)≤B) :
    Integrable (fun xy:K×K=>logKernel xy.1 xy.2) (ν.prod μ) := by
  have hm : AEStronglyMeasurable (fun xy:K×K=>logKernel xy.1 xy.2) (ν.prod μ) :=
    measurable_logKernel.aestronglyMeasurable
  refine (integrable_prod_iff hm).2 ⟨hr.mono fun _ hx=>hx.1,?_⟩
  apply (integrable_const B).mono' hm.norm.integral_prod_right'
  filter_upwards [hr] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun y=>norm_nonneg _) ]
  simpa only [Real.norm_eq_abs] using hx.2

theorem mixed_integrable_of_potential_lower (hK:IsCompact K) (hne:K.Nonempty)
    (μ ν:Measure K) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    {L:ℝ} (hr:∀ᵐ x∂ν,(L:EReal)≤extendedLogPotential μ x) :
    Integrable (fun xy:K×K=>logKernel xy.1 xy.2) (ν.prod μ) := by
  obtain ⟨B,hB,hlog,_⟩ := exists_kernel_upper hK hne
  apply mixed_integrable_of_rows μ ν (B:=2*B-L)
  filter_upwards [hr] with x hx
  exact ⟨(finite_extended_row hK hne μ hx).2.1,
    finite_extended_row_abs_le hK hne μ hx hB hlog⟩

theorem mixedLogEnergy_eq_integral (μ ν:Measure K) [SFinite μ] [SFinite ν]
    (hi:Integrable (fun xy:K×K=>logKernel xy.1 xy.2) (ν.prod μ)) :
    mixedLogEnergy ν μ = ∫ x,logPotential μ x∂ν := by
  unfold mixedLogEnergy logPotential
  exact integral_prod _ hi

theorem logEnergy_le_log_two (μ:Measure K) [IsProbabilityMeasure μ]
    (hKd:∀ x:K, ‖(x:ℂ)‖≤1)
    (hi:Integrable (fun xy:K×K=>logKernel xy.1 xy.2) (μ.prod μ)) :
    logEnergy μ ≤ Real.log 2 := by
  unfold logEnergy
  calc
    _ ≤ ∫ _xy:K×K, Real.log 2 ∂(μ.prod μ) := by
      apply integral_mono hi (integrable_const _)
      intro xy
      by_cases he : xy.1=xy.2
      · simp [logKernel,he,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
      · apply Real.log_le_log (dist_pos.mpr he)
        change dist (xy.1:ℂ) (xy.2:ℂ) ≤ 2
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [hKd xy.1,hKd xy.2])
    _ = _ := by simp [integral_const,probReal_univ]

#print axioms finite_extended_row
#print axioms finite_log_of_trunc_ge
end GHRAOne
