module
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal NNReal BigOperators

def dyWidth (d : ℕ) : ℝ := ((1:ℝ)/2)^d
def thickDyadic (d : ℕ) (z : ℤ) : Set ℝ :=
  Icc (((z:ℝ)-1)*dyWidth d) (((z:ℝ)+2)*dyWidth d)
def dyWeight (s : ℝ≥0) (d : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (dyWidth d)) ^ (s:ℝ)

/-- Select a triple-width dyadic window containing an arbitrary set whose
diameter is at most the grid width; this does not assume measurability. -/
theorem subset_thickDyadic (U : Set ℝ) (d : ℕ)
    (h : ∀ x ∈ U, ∀ y ∈ U, |y-x| ≤ dyWidth d) :
    ∃ z : ℤ, U ⊆ thickDyadic d z := by
  classical
  by_cases hu : U.Nonempty
  · obtain ⟨x,hx⟩ := hu
    have hw : 0 < dyWidth d := by dsimp [dyWidth]; positivity
    let z : ℤ := ⌊x / dyWidth d⌋
    have hlo : (z:ℝ)*dyWidth d ≤ x :=
      (le_div_iff₀ hw).1 (Int.floor_le _)
    have hhi : x < ((z:ℝ)+1)*dyWidth d :=
      (div_lt_iff₀ hw).1 (Int.lt_floor_add_one _)
    refine ⟨z, fun y hy => ?_⟩
    obtain ⟨h1,h2⟩ := abs_le.mp (h x hx y hy)
    constructor
    · change ((z:ℝ)-1)*dyWidth d ≤ y
      nlinarith
    · change y ≤ ((z:ℝ)+2)*dyWidth d
      nlinarith
  · exact ⟨0, by simpa [Set.not_nonempty_iff_eq_empty.mp hu]⟩

private theorem dyWeight_small (s : ℝ≥0) (hs : 0<s) (δ : ℝ≥0) (hδ : 0<δ) :
    ∃ d, dyWeight s d ≤ (δ : ℝ≥0∞) := by
  have hp : (0:ℝ)<(s:ℝ) := by exact_mod_cast hs
  obtain ⟨d,hd⟩ := exists_pow_lt_of_lt_one (show 0<(δ:ℝ) by exact_mod_cast hδ)
    (Real.rpow_lt_one (show 0≤(1:ℝ)/2 by norm_num) (by norm_num) hp)
  have he : (((1:ℝ)/2)^d)^(s:ℝ) = (((1:ℝ)/2)^(s:ℝ))^d := by
    rw [← Real.rpow_natCast_mul (by norm_num : 0≤(1:ℝ)/2),
        mul_comm (d:ℝ), Real.rpow_mul_natCast (by norm_num : 0≤(1:ℝ)/2)]
  refine ⟨d, ?_⟩
  rw [dyWeight,dyWidth, ENNReal.ofReal_rpow_of_pos (by positivity), he,
      ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hd.le

/-- Countable Hausdorff covers may include empty sets or genuine
singletons. The arbitrary positive summable error budgets in this lemma
pay exactly for their small enclosing dyadic cylinders. -/
theorem thicken_one (s : ℝ≥0) (hs : 0<s) (hs1 : s≤1) (U : Set ℝ)
    (hu : ediam U ≤ 1) (δ : ℝ≥0) (hδ : 0<δ) :
    ∃ d z, U ⊆ thickDyadic d z ∧ dyWeight s d ≤
      2 * (⨆ _ : U.Nonempty, ediam U ^ (s:ℝ)) + (δ:ℝ≥0∞) := by
  classical
  have hfin : ediam U ≠ ⊤ := (hu.trans_lt ENNReal.one_lt_top).ne
  have hdist : ∀ x ∈ U, ∀ y ∈ U, |y-x| ≤ (ediam U).toReal := by
    intro x hx y hy
    simpa [Real.dist_eq,Metric.diam] using Metric.dist_le_diam_of_mem' hfin hy hx
  by_cases hpos : 0 < (ediam U).toReal
  · have hdiam1 : (ediam U).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) hu
    obtain ⟨d,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one hpos hdiam1
      (by norm_num : 0<(1:ℝ)/2) (by norm_num)
    obtain ⟨z,hz⟩ := subset_thickDyadic U d (fun x hx y hy => (hdist x hx y hy).trans hhi)
    have hw : dyWidth d ≤ 2*(ediam U).toReal := by
      rw [pow_succ] at hlo
      dsimp [dyWidth]
      linarith
    have neU : U.Nonempty := by
      by_contra he
      simp [Set.not_nonempty_iff_eq_empty.mp he] at hpos
    have h : ENNReal.ofReal (dyWidth d) ≤ 2 * ediam U := by
      simpa [ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)), ENNReal.ofReal_toReal hfin]
        using ENNReal.ofReal_le_ofReal hw
    have h₂ : (2:ℝ≥0∞)^(s:ℝ) ≤ 2 := by
      simpa using ENNReal.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ≥0∞))
        (show (s:ℝ)≤1 by exact_mod_cast hs1)
    refine ⟨d,z,hz,?_⟩
    calc
      dyWeight s d ≤ (2 * ediam U) ^ (s:ℝ) := ENNReal.rpow_le_rpow h s.2
      _ = (2:ℝ≥0∞)^(s:ℝ) * (ediam U)^(s:ℝ) := ENNReal.mul_rpow_of_nonneg _ _ s.2
      _ ≤ 2 * (⨆ _ : U.Nonempty, ediam U ^ (s:ℝ)) :=
        mul_le_mul' h₂ (le_iSup (fun _ : U.Nonempty => ediam U ^ (s:ℝ)) neU)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · obtain ⟨d,hd⟩ := dyWeight_small s hs δ hδ
    obtain ⟨z,hz⟩ := subset_thickDyadic U d (fun x hx y hy =>
      (hdist x hx y hy).trans ((le_of_not_gt hpos).trans (by dsimp [dyWidth]; positivity)))
    exact ⟨d,z,hz,hd.trans (le_add_of_nonneg_left (by positivity))⟩

def ThickContentFloor (S : Set ℝ) (s c : ℝ≥0) : Prop :=
  ∀ (d : ℕ→ℕ) (z : ℕ→ℤ), S ⊆ ⋃ i, thickDyadic (d i) (z i) →
    (c:ℝ≥0∞) ≤ ∑' i, dyWeight s (d i)

/-- A positive cutset-content bound implies the literal mathlib dimension
bound, not just lower box or packing dimension. -/
theorem dimH_of_thickContentFloor {S : Set ℝ} {s c : ℝ≥0}
    (hs : 0<s) (hs1 : s≤1) (hc : 0<c) (hfloor : ThickContentFloor S s c) :
    (s:ℝ≥0∞) ≤ dimH S := by
  classical
  apply le_dimH_of_hausdorffMeasure_ne_zero
  intro hzero
  let η : ℝ≥0 := c/4
  have hη : 0<η := by dsimp [η]; positivity
  have hη' : (0:ℝ≥0∞)<η := ENNReal.coe_pos.mpr hη
  have hzero' := hzero
  rw [hausdorffMeasure_apply] at hzero'
  have hex : ∃ t : ℕ → Set ℝ, S ⊆ ⋃ i, t i ∧ (∀ i, ediam (t i) ≤ 1) ∧
      (∑' i, ⨆ _ : (t i).Nonempty, ediam (t i) ^ (s:ℝ)) < (η:ℝ≥0∞) := by
    have h := (le_iSup₂ (f := fun (r:ℝ≥0∞) (_:0<r) =>
      ⨅ (t : ℕ → Set ℝ) (_ : S ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s:ℝ)) 1 zero_lt_one).trans_lt
        (hzero'.symm ▸ hη')
    simpa only [iInf_lt_iff, exists_prop] using h
  obtain ⟨t, hSt, hdiam, hcost⟩ := hex
  obtain ⟨δ, hδ, hBudget⟩ := ENNReal.exists_pos_sum_of_countable hη'.ne' ℕ
  choose d z hsub hbound using fun i => thicken_one s hs hs1 (t i) (hdiam i) (δ i) (hδ i)
  have hsum := hfloor d z (hSt.trans (iUnion_mono hsub))
  have hbad : (c:ℝ≥0∞) ≤ 2*(η:ℝ≥0∞)+η := by
    calc
      (c:ℝ≥0∞) ≤ ∑' i, dyWeight s (d i) := hsum
      _ ≤ ∑' i, (2 * (⨆ _ : (t i).Nonempty, ediam (t i)^(s:ℝ)) + (δ i:ℝ≥0∞)) :=
        ENNReal.tsum_le_tsum hbound
      _ = 2 * (∑' i, ⨆ _ : (t i).Nonempty, ediam (t i)^(s:ℝ)) + ∑' i, (δ i:ℝ≥0∞) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ ≤ _ := add_le_add (mul_le_mul_right hcost.le _) hBudget.le
  have hn : c ≤ 2*η+η := by exact_mod_cast hbad
  have hr : (c:ℝ) ≤ 2*(η:ℝ)+(η:ℝ) := by exact_mod_cast hn
  change (c:ℝ) ≤ 2*((c:ℝ)/4)+(c:ℝ)/4 at hr
  have hcr : (0:ℝ)<c := by exact_mod_cast hc
  linarith

end Erdos1991Cesaro.FixedCheb
