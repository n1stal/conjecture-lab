module
public import GHRAOneWeakLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace GHRAOne
open MeasureTheory Filter Set Finset
open scoped Topology BigOperators Classical ENNReal

variable {K : Set ℂ}

def goodAnchors (μ : Measure K) (γ : ℝ) : Set K := {x | γ≤logPotential μ x}

theorem goodAnchors_measurable (μ : Measure K) [SFinite μ] (γ : ℝ) :
    MeasurableSet (goodAnchors μ γ) :=
  measurableSet_le measurable_const (measurable_logPotential μ)

/-- Same original literal event, now coupled only to finite iid products. -/
def prefixGood (μ : Measure K) (γ : ℝ) (n : ℕ) : Set (K × (Fin n→K)) :=
  {p | p.1∈goodAnchors μ γ ∧ γ*(n:ℝ)/2≤∑ j:Fin n, logKernel p.1 (p.2 j) ∧
       ∀ j:Fin n, Real.exp (-(γ/16)*((n:ℝ)+1)) < dist p.1 (p.2 j)}

theorem prefixGood_measurable (μ : Measure K) [SFinite μ] (γ : ℝ) (n : ℕ) :
    MeasurableSet (prefixGood μ γ n) := by
  have hs : Measurable (fun p : K × (Fin n→K) => ∑j:Fin n,logKernel p.1 (p.2 j)) := by
    apply Finset.measurable_sum Finset.univ
    intro j _
    exact measurable_logKernel.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hd (j : Fin n) : MeasurableSet {p : K × (Fin n→K) |
      Real.exp (-(γ/16)*((n:ℝ)+1)) < dist p.1 (p.2 j)} :=
    measurableSet_lt measurable_const (measurable_fst.dist ((measurable_pi_apply j).comp measurable_snd))
  have hsum : MeasurableSet {p : K × (Fin n→K) |
      γ*(n:ℝ)/2≤∑ j:Fin n, logKernel p.1 (p.2 j)} :=
    measurableSet_le measurable_const hs
  have hm := ((goodAnchors_measurable μ γ).preimage measurable_fst).inter
      (hsum.inter (MeasurableSet.iInter hd))
  convert hm using 1
  ext p
  simp [prefixGood]

private def sectionGood (μ : Measure K) (γ : ℝ) (n : ℕ) (x : K) : Set (Fin n→K) :=
  Prod.mk x ⁻¹' prefixGood μ γ n

private theorem sectionGood_measurable (μ : Measure K) [SFinite μ] (γ : ℝ) (n : ℕ) (x : K) :
    MeasurableSet (sectionGood μ γ n x) :=
  (prefixGood_measurable μ γ n).preimage (measurable_const.prodMk measurable_id)

private def sectionProb (μ : Measure K) (γ : ℝ) (n : ℕ) (x : K) : ℝ :=
  (finiteIID μ n).real (sectionGood μ γ n x)

private theorem sectionProb_measurable (μ : Measure K) [IsProbabilityMeasure μ]
    (γ : ℝ) (n : ℕ) : Measurable (sectionProb μ γ n) := by
  exact (measurable_measure_prodMk_left (ν := finiteIID μ n)
    (prefixGood_measurable μ γ n)).ennreal_toReal

private theorem collision_null (μ : Measure K) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (x : K) (n : ℕ) :
    (finiteIID μ n).real {z : Fin n→K | ∃ j, z j=x}=0 := by
  have h : ∀ᵐ z ∂finiteIID μ n, ∀ j : Fin n, z j≠x := by
    apply ae_all_iff.mpr
    intro j
    exact (finite_eval μ j).quasiMeasurePreserving.ae (μ.ae_ne x)
  have h' : (finiteIID μ n) {z : Fin n→K | ∃ j, z j=x}=0 := by
    rw [ae_iff] at h
    simpa only [not_forall,not_ne_iff] using h
  rw [measureReal_def,h',ENNReal.toReal_zero]

/-- Conditional empirical success from a finite weak law and a
finite-product union-tail bound. No infinite product or strong law. -/
private theorem sectionProb_tendsto_one (μ : Measure K) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (x : K) (hint : Integrable (logKernel x) μ)
    {γ : ℝ} (hγ : 0<γ) (hx : x∈goodAnchors μ γ) :
    Tendsto (fun n => sectionProb μ γ n x) atTop (𝓝 1) := by
  let f := logKernel x
  have hf : Measurable f := measurable_logKernel.comp (measurable_const.prodMk measurable_id)
  let W := fun n : ℕ => {z : Fin n→K |
    γ/2 ≤ |(∑ i:Fin n, f (z i))/(n:ℝ) - ∫ y,f y ∂μ|}
  let T := fun n : ℕ => {z : Fin n→K |
    ∃ i : Fin n, (γ/16)*((n:ℝ)+1) ≤ |f (z i)|}
  let D := fun n : ℕ => {z : Fin n→K | ∃ i : Fin n, z i=x}
  have hw : Tendsto (fun n => (finiteIID μ n).real (W n)) atTop (𝓝 0) :=
    finite_weak_law μ f hf hint (show 0<γ/2 by positivity)
  have ht : Tendsto (fun n => (finiteIID μ n).real (T n)) atTop (𝓝 0) :=
    finite_max_sublinear μ f hf hint (show 0<γ/16 by positivity)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (finiteIID μ n).real (sectionGood μ γ n x)ᶜ ≤
        (finiteIID μ n).real (W n)+(finiteIID μ n).real (T n) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hsub : (sectionGood μ γ n x)ᶜ ⊆ W n ∪ T n ∪ D n := by
      intro z hz
      by_contra hbad
      have hW : z∉W n := fun h=>hbad (Or.inl (Or.inl h))
      have hT : z∉T n := fun h=>hbad (Or.inl (Or.inr h))
      have hD : z∉D n := fun h=>hbad (Or.inr h)
      apply hz
      change x∈goodAnchors μ γ ∧ γ*(n:ℝ)/2≤∑ j:Fin n, logKernel x (z j) ∧
        ∀ j:Fin n, Real.exp (-(γ/16)*((n:ℝ)+1)) < dist x (z j)
      refine ⟨hx,?_,?_⟩
      · have hW' : |(∑ i:Fin n,f (z i))/(n:ℝ) - ∫ y,f y ∂μ|<γ/2 :=
          lt_of_not_ge hW
        have hlow := (abs_lt.mp hW').1
        have hpot : γ ≤ ∫ y,f y ∂μ := hx
        have hmean : γ/2 < (∑ i:Fin n,f (z i))/(n:ℝ) := by linarith
        have hnR : 0<(n:ℝ) := by exact_mod_cast hn
        have hsum := (lt_div_iff₀ hnR).mp hmean
        change γ*(n:ℝ)/2≤ ∑ j:Fin n,f (z j)
        linarith
      · intro j
        have hj : z j ≠ x := fun he=>hD ⟨j,he⟩
        have hd : 0<dist x (z j) := dist_pos.mpr hj.symm
        have hb : |f (z j)|<(γ/16)*((n:ℝ)+1) :=
          lt_of_not_ge (fun he=>hT ⟨j,he⟩)
        have hlow := (abs_lt.mp hb).1
        apply (Real.lt_log_iff_exp_lt hd).mp
        change -(γ/16)*((n:ℝ)+1) < f (z j)
        linarith
    calc
      _ ≤ (finiteIID μ n).real (W n ∪ T n ∪ D n) := measureReal_mono hsub
      _ ≤ (finiteIID μ n).real (W n ∪ T n)+(finiteIID μ n).real (D n) :=
        measureReal_union_le _ _
      _ ≤ _ := by
        rw [show (finiteIID μ n).real (D n)=0 from collision_null μ x n,add_zero]
        exact measureReal_union_le _ _
  have hc : Tendsto (fun n => (finiteIID μ n).real (sectionGood μ γ n x)ᶜ)
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hbound
      (by simpa using hw.add ht)
  have he : (fun n => sectionProb μ γ n x) =
      fun n => 1-(finiteIID μ n).real (sectionGood μ γ n x)ᶜ := by
    funext n
    have h := measureReal_add_measureReal_compl (μ:=finiteIID μ n)
      (sectionGood_measurable μ γ n x)
    rw [probReal_univ] at h
    unfold sectionProb
    linarith
  rw [he]
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hc

/-- The actual finite iid success mass tends to the mass of positive anchors,
by dominated convergence in the anchor variable only. -/
theorem finiteGood_tendsto (μ : Measure K) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hrows : ∀ᵐ x ∂μ, Integrable (logKernel x) μ)
    {γ : ℝ} (hγ : 0<γ) :
    Tendsto (fun n : ℕ => (μ.prod (finiteIID μ n)).real (prefixGood μ γ n))
      atTop (𝓝 (μ.real (goodAnchors μ γ))) := by
  let q : ℕ → K → ℝ := sectionProb μ γ
  let g : K → ℝ := (goodAnchors μ γ).indicator 1
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n=>q n x) atTop (𝓝 (g x)) := by
    filter_upwards [hrows] with x hx
    by_cases hgood : x∈goodAnchors μ γ
    · have h := sectionProb_tendsto_one μ x hx hγ hgood
      simpa [q,g,hgood] using h
    · have he (n : ℕ) : sectionGood μ γ n x=∅ := by
        ext z
        simp [sectionGood,prefixGood,hgood]
      have hq : (fun n=>q n x)=fun _=>0 := by
        funext n
        simp [q,sectionProb,he n]
      rw [hq]
      simpa [g,hgood] using (tendsto_const_nhds (x:=(0:ℝ)))
  have hconv := tendsto_integral_of_dominated_convergence (μ:=μ) (fun _ : K=>(1:ℝ))
    (fun n=>(sectionProb_measurable μ γ n).aestronglyMeasurable)
    (integrable_const 1)
    (fun n=>Eventually.of_forall fun x=>by
      change ‖sectionProb μ γ n x‖≤1
      unfold sectionProb
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
    hlim
  have hprod (n : ℕ) : (∫ x, sectionProb μ γ n x ∂μ) =
      (μ.prod (finiteIID μ n)).real (prefixGood μ γ n) := by
    unfold sectionProb sectionGood
    simp only [measureReal_def]
    rw [Measure.prod_apply (prefixGood_measurable μ γ n),
      integral_toReal (measurable_measure_prodMk_left (prefixGood_measurable μ γ n)).aemeasurable
        (Eventually.of_forall fun _=> measure_lt_top _ _)]
  change Tendsto (fun n => ∫ x,sectionProb μ γ n x∂μ) atTop (𝓝 (∫ x,g x∂μ)) at hconv
  simp_rw [hprod] at hconv
  simpa only [g,integral_indicator_one (goodAnchors_measurable μ γ)] using hconv

end GHRAOne
