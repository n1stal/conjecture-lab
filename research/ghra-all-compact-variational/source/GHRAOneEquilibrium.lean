module
public import GHRAOneFekete
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Finset
open scoped BigOperators Classical ENNReal Topology

namespace GHRAOne
variable {K : Set ℂ}

/-- Uniform finite upper bound on the true truncated and real log kernels. -/
theorem exists_kernel_upper (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x y : K, logKernel x y ≤ B) ∧
      (∀ R : ℕ, ∀ x y : K, truncKernel R x y ≤ B) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨z,hz⟩ := hne
  letI : Nonempty K := ⟨⟨z,hz⟩⟩
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set (K×K)).Nonempty)
    (continuous_fst.dist continuous_snd).continuousOn
  let B : ℝ := max 1 (dist w.1 w.2)
  have hb : 1 ≤ B := le_max_left _ _
  have hd (x y : K) : dist x y ≤ B :=
    (hw (Set.mem_univ (x,y))).trans (le_max_right _ _)
  refine ⟨B, by linarith, ?_, ?_⟩
  · intro x y
    by_cases h : x=y
    · subst y
      simp [logKernel]
      linarith
    · have H := Real.log_le_sub_one_of_pos (dist_pos.mpr h)
      unfold logKernel
      linarith [hd x y]
  · intro R x y
    have he : Real.exp (-(R:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hm : max (dist x y) (Real.exp (-(R:ℝ))) ≤ B := max_le (hd x y) (he.trans hb)
    have hp : 0 < max (dist x y) (Real.exp (-(R:ℝ))) :=
      (Real.exp_pos _).trans_le (le_max_right _ _)
    unfold truncKernel
    linarith [Real.log_le_sub_one_of_pos hp]

theorem truncKernel_antitone (x y : K) : Antitone (fun R : ℕ => truncKernel R x y) := by
  intro R S h
  unfold truncKernel
  apply Real.log_le_log ((Real.exp_pos _).trans_le (le_max_right _ _))
  apply max_le_max le_rfl
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (by exact_mod_cast h)

theorem truncKernel_eventually_eq (x y : K) (h : x ≠ y) :
    ∀ᶠ R : ℕ in atTop, truncKernel R x y = logKernel x y := by
  have he : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [he.eventually_lt_const (dist_pos.mpr h)] with R hR
  simp [truncKernel, logKernel, max_eq_left hR.le]

/-- A probability for which all finitely truncated energies are
nonnegative is point-null and has a genuinely integrable real log
kernel. The negative diagonal divergence is explicitly excluded by
monotone convergence; there is no use of Real.log 0=0 as energy. -/
theorem finite_log_of_trunc_nonneg (hK : IsCompact K) (hne : K.Nonempty)
    (μ : Measure K) [IsProbabilityMeasure μ]
    (hE : ∀ R : ℕ, 0 ≤ truncEnergy μ R) :
    NullSingletonClass μ ∧
      Integrable (fun xy : K×K => logKernel xy.1 xy.2) (μ.prod μ) ∧
      0 ≤ logEnergy μ := by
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
  have hFR (R : ℕ) : (∫⁻ xy, F R xy ∂M) ≤ ENNReal.ofReal B := by
    have hiB : Integrable (fun xy : K×K => B-truncKernel R xy.1 xy.2) M :=
      (integrable_const B).sub (hTR R)
    dsimp only [F]
    rw [← ofReal_integral_eq_lintegral_ofReal hiB
      (Eventually.of_forall (hnonneg R))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub (integrable_const B) (hTR R), integral_const, probReal_univ, one_smul]
    exact sub_le_self B (hE R)
  have hGL : (∫⁻ xy, G xy ∂M) ≤ ENNReal.ofReal B := by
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

def mixedLogEnergy (μ ν : Measure K) : ℝ :=
  ∫ xy : K×K, logKernel xy.1 xy.2 ∂(μ.prod ν)

theorem mixedLogEnergy_comm (μ ν : Measure K) [SFinite μ] [SFinite ν] :
    mixedLogEnergy μ ν = mixedLogEnergy ν μ := by
  unfold mixedLogEnergy
  rw [← integral_prod_swap]
  apply integral_congr_ae
  exact Eventually.of_forall (fun xy => logKernel_comm _ _)

/-- The actual first-variation calculation with a bounded-density
perturbation. No normalized restriction or general Frostman theorem
is assumed. If I(μ)=0 is maximal, every measurable restriction has
nonpositive cross energy with μ. -/
theorem equilibrium_cross_nonpos (hK : IsCompact K) (hne : K.Nonempty)
    (hcap : CapacityOne K) (μ : Measure K) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hint : Integrable (fun xy : K×K => logKernel xy.1 xy.2) (μ.prod μ))
    (hzero : logEnergy μ = 0) (A : Set K) (hA : MeasurableSet A) :
    mixedLogEnergy (μ.restrict A) μ ≤ 0 := by
  let ν := μ.restrict A
  let k : K×K → ℝ := fun xy => logKernel xy.1 xy.2
  have hi01 : Integrable k (μ.prod ν) :=
    hint.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hi10 : Integrable k (ν.prod μ) :=
    hint.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hi11 : Integrable k (ν.prod ν) :=
    hint.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  let a : ℝ := μ.real A
  let J : ℝ := mixedLogEnergy ν μ
  let E : ℝ := logEnergy ν
  change J ≤ 0
  by_contra! hJ
  let t : ℝ := min (1/2) (J/(|E|+J+1))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hJ (by positivity))
  have ht2 : t ≤ 1/2 := min_le_left _ _
  have hsmall : t*|E| < J := by
    have ht' := min_le_right (1/2:ℝ) (J/(|E|+J+1))
    have HH := (le_div_iff₀ (show 0 < |E|+J+1 by positivity)).mp ht'
    nlinarith [mul_pos ht hJ]
  let c : ℝ := 1-t*a
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := measureReal_le_one
  have hc : 1/2 ≤ c := by
    have hh : t*a ≤ t*1 := mul_le_mul_of_nonneg_left ha1 ht.le
    dsimp [c]
    linarith
  have hc0 : 0 ≤ c := by linarith
  let u : ℝ≥0∞ := ENNReal.ofReal c
  let v : ℝ≥0∞ := ENNReal.ofReal t
  let ρ : Measure K := u • μ + v • ν
  have hu : u ≠ ∞ := ENNReal.ofReal_ne_top
  have hv : v ≠ ∞ := ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure (u • μ) := μ.smul_finite hu
  letI : IsFiniteMeasure (v • ν) := ν.smul_finite hv
  have hρprob : IsProbabilityMeasure ρ := by
    constructor
    have hAcast : ENNReal.ofReal a = μ A :=
      ENNReal.ofReal_toReal (measure_ne_top μ A)
    dsimp [ρ,ν]
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, ← hAcast]
    change ENNReal.ofReal c + ENNReal.ofReal t * ENNReal.ofReal a = 1
    rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_add hc0 (mul_nonneg ht.le ha0)]
    have heq : c+t*a=1 := by dsimp [c]; ring
    rw [heq, ENNReal.ofReal_one]
  letI : IsProbabilityMeasure ρ := hρprob
  have hρatom : NullSingletonClass ρ := by
    constructor
    intro x
    simp [ρ,ν,Measure.add_apply,Measure.smul_apply]
  letI : NullSingletonClass ρ := hρatom
  have hP : ρ.prod ρ =
      (u • (u • μ.prod μ) + u • (v • μ.prod ν)) +
      (v • (u • ν.prod μ) + v • (v • ν.prod ν)) := by
    dsimp [ρ]
    rw [Measure.add_prod, Measure.prod_add, Measure.prod_add]
    simp only [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, mul_comm]
  have h00 := (hint.smul_measure hu).smul_measure hu
  have h01 := (hi01.smul_measure hv).smul_measure hu
  have h10 := (hi10.smul_measure hu).smul_measure hv
  have h11 := (hi11.smul_measure hv).smul_measure hv
  have hρint : Integrable k (ρ.prod ρ) := by
    rw [hP]
    exact (h00.add_measure h01).add_measure (h10.add_measure h11)
  have hquad : logEnergy ρ = 2*c*t*J+t^2*E := by
    unfold logEnergy
    rw [hP, integral_add_measure (h00.add_measure h01) (h10.add_measure h11),
      integral_add_measure h00 h01, integral_add_measure h10 h11]
    simp only [integral_smul_measure, smul_eq_mul]
    have h00' : (∫ xy : K×K, k xy ∂(μ.prod μ)) = 0 := hzero
    have h01' : (∫ xy : K×K, k xy ∂(μ.prod ν)) = J := mixedLogEnergy_comm μ ν
    have h10' : (∫ xy : K×K, k xy ∂(ν.prod μ)) = J := rfl
    have h11' : (∫ xy : K×K, k xy ∂(ν.prod ν)) = E := rfl
    change u.toReal*(u.toReal*(∫ xy,k xy ∂(μ.prod μ)))+
      u.toReal*(v.toReal*(∫ xy,k xy ∂(μ.prod ν)))+
      (v.toReal*(u.toReal*(∫ xy,k xy ∂(ν.prod μ)))+
      v.toReal*(v.toReal*(∫ xy,k xy ∂(ν.prod ν)))) = _
    rw [h00',h01',h10',h11']
    simp only [u,v,ENNReal.toReal_ofReal hc0,ENNReal.toReal_ofReal ht.le]
    ring
  have hle := logEnergy_nonpos_of_capacityOne hK hne hcap ρ hρint
  rw [hquad] at hle
  have hpos1 : t*J ≤ 2*c*t*J := by
    have hh := mul_nonneg (show 0 ≤ 2*c-1 by linarith) (mul_nonneg ht.le hJ.le)
    nlinarith
  have hpos2 : -(t^2*|E|) ≤ t^2*E := by
    have hh := mul_le_mul_of_nonneg_left (neg_abs_le E) (sq_nonneg t)
    nlinarith
  have hpos3 : t^2*|E| < t*J := by
    have hh := mul_lt_mul_of_pos_left hsmall ht
    nlinarith
  linarith

/-- Literal critical-capacity equilibrium, with only the pointwise-a.e.
zero-potential Frostman property that the proof actually needs. -/
theorem capacityOne_equilibrium (hK : IsCompact K) (hne : K.Nonempty)
    (hcap : CapacityOne K) :
    ∃ μ : Measure K, Equilibrium μ := by
  obtain ⟨π,hπ⟩ := capacityOne_trunc_equilibrium hK hne hcap
  let μ : Measure K := π
  letI : IsProbabilityMeasure μ := inferInstance
  obtain ⟨hna,hint,hE⟩ := finite_log_of_trunc_nonneg hK hne μ hπ
  letI : NullSingletonClass μ := hna
  have hzero : logEnergy μ = 0 :=
    le_antisymm (logEnergy_nonpos_of_capacityOne hK hne hcap μ hint) hE
  have hUintegrable : Integrable (logPotential μ) μ := hint.integral_prod_left
  have hUmean : (∫ x, logPotential μ x ∂μ) = 0 := by
    unfold logPotential
    rw [← integral_prod _ hint]
    exact hzero
  have hUneg : ∀ᵐ x ∂μ, logPotential μ x ≤ 0 := by
    by_contra hbad
    let A : Set K := {x | 0 < logPotential μ x}
    have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_logPotential μ)
    have hmass : μ A ≠ 0 := by
      intro h
      apply hbad
      rw [ae_iff]
      simpa only [not_le] using h
    have hpos : 0 < ∫ x in A, logPotential μ x ∂μ := by
      simpa [A] using setIntegral_gt_gt (R:=0) (by norm_num) hUintegrable.integrableOn hmass
    have hi : Integrable (fun xy : K×K => logKernel xy.1 xy.2) ((μ.restrict A).prod μ) :=
      hint.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hcross := equilibrium_cross_nonpos hK hne hcap μ hint hzero A hA
    rw [mixedLogEnergy, integral_prod _ hi] at hcross
    exact (not_lt_of_ge hcross) hpos
  have hUz : ∀ᵐ x ∂μ, logPotential μ x = 0 := by
    have hn : 0 ≤ᵐ[μ] fun x => -logPotential μ x :=
      hUneg.mono (fun x hx => neg_nonneg.mpr hx)
    have hI : (∫ x, -logPotential μ x ∂μ) = 0 := by rw [integral_neg,hUmean,neg_zero]
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hUintegrable.neg).mp hI
    filter_upwards [hz] with x hx
    exact neg_eq_zero.mp hx
  obtain ⟨B,hB,hupper,_⟩ := exists_kernel_upper hK hne
  have hrows : LogRows μ := by
    refine ⟨2*B, by positivity, ?_⟩
    filter_upwards [hint.prod_right_ae,hUz] with x hx hz
    refine ⟨hx,?_⟩
    have hpoint (y : K) : |logKernel x y| ≤ 2*B-logKernel x y := by
      rw [abs_le]
      constructor <;> linarith [hupper x y]
    have hh := integral_mono hx.abs ((integrable_const (2*B)).sub hx) hpoint
    change (∫ y, |logKernel x y| ∂μ) ≤ (∫ y, 2*B-logKernel x y ∂μ) at hh
    rw [integral_sub (integrable_const (2*B)) hx, integral_const, probReal_univ,one_smul] at hh
    change (∫ y, |logKernel x y| ∂μ) ≤ 2*B-logPotential μ x at hh
    simpa [hz] using hh
  exact ⟨μ, inferInstance,hna,hrows,hUz⟩

end GHRAOne
