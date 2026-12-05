module
public import WrongLimitBase
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section
noncomputable section
namespace TuranErdos1980
open Polynomial Finset Set Filter MeasureTheory
open scoped BigOperators Topology Classical Polynomial ENNReal

/-- Native normalized empirical nodal measure. -/
def empiricalMeasure (X:Rows) (n:ℕ) : Measure ℝ :=
  ((↑(n+1):ℝ≥0∞)⁻¹) • Measure.sum (fun i:Fin (n+1) => Measure.dirac (X n i:ℝ))

theorem empiricalMeasure_probability (X:Rows) (n:ℕ) :
    empiricalMeasure X n Set.univ=1 := by
  unfold empiricalMeasure
  rw [smul_apply,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

theorem empiricalMeasure_cdf (X:Rows) (n:ℕ) (a:ℝ) :
    (empiricalMeasure X n (Set.Iic a)).toReal =
      ((Finset.univ.filter (fun i:Fin (n+1)=>(X n i:ℝ)≤a)).card:ℝ) /
        ((n+1:ℕ):ℝ) := by
  unfold empiricalMeasure
  rw [smul_apply,Measure.sum_apply _ measurableSet_Iic,tsum_fintype]
  have hs : (∑ i:Fin (n+1),Measure.dirac (X n i:ℝ) (Set.Iic a)) =
      ((Finset.univ.filter (fun i:Fin (n+1)=>(X n i:ℝ)≤a)).card:ℝ≥0∞) := by
    calc
      _ = ∑ i:Fin (n+1), if (X n i:ℝ)≤a then (1:ℝ≥0∞) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Measure.dirac_apply]
        simp [Set.indicator]
      _ = ∑ i ∈ Finset.univ.filter (fun i:Fin (n+1)=>(X n i:ℝ)≤a),
          (1:ℝ≥0∞) := by rw [Finset.sum_filter]
      _ = _ := by simp
  rw [hs,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  ring

theorem empiricalMeasure_uniform_cdf {X:Rows} (h:rows_uniform X) :
    ∀ a∈Set.Icc (-1:ℝ) 1,
      Tendsto (fun n:ℕ=>(empiricalMeasure X n (Set.Iic a)).toReal)
        atTop (𝓝 ((a+1)/2)) := by
  intro a ha
  simpa only [empiricalMeasure_cdf] using h a ha

/-- Geometrically small exceptional sets are eventually avoided a.e. -/
theorem ae_eventually_outside (U:ℕ→Set ℝ)
    (hU:∀ j,volume (U j)≤ENNReal.ofReal ((1/2:ℝ)^(j+1))) :
    ∀ᵐ x:ℝ ∂volume, ∀ᶠ j:ℕ in atTop, x∉U j := by
  have hgeom : Summable (fun j:ℕ=>(1/2:ℝ)^(j+1)) := by
    simp_rw [pow_succ]
    exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)).mul_right _
  have hfin' : (∑' j:ℕ,ENNReal.ofReal ((1/2:ℝ)^(j+1)))≠∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) hgeom]
    simp
  have hs : (∑' j:ℕ,volume (U j))≠∞ :=
    ne_top_of_le_ne_top hfin' (tsum_le_tsum hU)
  have hfin := MeasureTheory.ae_finite_setOfPred_mem (μ:=volume) hs
  filter_upwards [hfin] with x hx
  obtain ⟨N,hN⟩ := hx.bddAbove
  filter_upwards [eventually_gt_atTop N] with j hj
  intro hmem
  exact (not_le_of_gt hj) (hN hmem)

/-- Actual degree-n interpolation on the real interval, with wrong
finite limit, viewed as a set of real points for Lebesgue measure. -/
def wrongReal (X:Rows) (f:C(Interval,ℝ)) : Set ℝ :=
  {x | ∃ hx:x∈Set.Icc (-1:ℝ) 1, ∃ L:ℝ,
    L≠f ⟨x,hx⟩ ∧ Tendsto
       (fun n:ℕ=>(interpolate X f n).eval x) atTop (𝓝 L)}

theorem wrongReal_subset (X:Rows) (f:C(Interval,ℝ)) :
    wrongReal X f ⊆ Set.Icc (-1:ℝ) 1 := by
  rintro x ⟨hx,_,_⟩
  exact hx

/-- A positive function whose actual interpolants approach zero a.e.
has a wrong-limit set of full Lebesgue measure two. -/
theorem wrongReal_full_measure {X:Rows} {f:C(Interval,ℝ)}
    (hf:∀ x,1<f x)
    (h:∀ᵐ x:ℝ ∂volume, x∈Set.Icc (-1:ℝ) 1 →
      Tendsto (fun n:ℕ=>(interpolate X f n).eval x) atTop (𝓝 0)) :
    volume (wrongReal X f)=2 := by
  have hae : ∀ᵐ x:ℝ ∂volume, x∈Set.Icc (-1:ℝ) 1 → x∈wrongReal X f := by
    filter_upwards [h] with x hx hxI
    refine ⟨hxI,0,?_,hx hxI⟩
    have hh := hf ⟨x,hxI⟩
    linarith
  have hz : volume (Set.Icc (-1:ℝ) 1 \ wrongReal X f)=0 := by
    have hz' := ae_iff.mp hae
    have he : {x:ℝ | ¬(x∈Set.Icc (-1:ℝ) 1 → x∈wrongReal X f)} =
        Set.Icc (-1:ℝ) 1 \ wrongReal X f := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_sdiff]
      tauto
    rwa [he] at hz'
  have hsub : wrongReal X f ⊆ Set.Icc (-1:ℝ) 1 := by
    rintro x ⟨hx,_,_⟩
    exact hx
  have he : wrongReal X f ∪ (Set.Icc (-1:ℝ) 1 \ wrongReal X f) =
        Set.Icc (-1:ℝ) 1 := by
    ext x
    simp only [Set.mem_union,Set.mem_sdiff]
    constructor
    · rintro (h|h)
      · exact hsub h
      · exact h.1
    · intro h
      by_cases hx:x∈wrongReal X f
      · exact Or.inl hx
      · exact Or.inr ⟨h,hx⟩
  have hvol : volume (Set.Icc (-1:ℝ) 1)=(2:ℝ≥0∞) := by
    rw [Real.volume_Icc]
    norm_num
  apply le_antisymm
  · calc
      _ ≤ volume (Set.Icc (-1:ℝ) 1) := measure_mono hsub
      _ = _ := hvol
  · have hu := measure_union_le (μ:=volume) (wrongReal X f)
      (Set.Icc (-1:ℝ) 1 \ wrongReal X f)
    rw [he,hz,add_zero,hvol] at hu
    exact hu

end TuranErdos1980
