module
public import ReddySeries
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section
noncomputable section
namespace ErdosReddy1976
open Finset Polynomial
open scoped BigOperators ENNReal

theorem eval_partialPoly (a : ℕ → ℝ) (d : ℕ) (x : ℝ) :
    (partialPoly a d).eval x = partialValue a d x := by
  simp [partialPoly, partialValue, Polynomial.eval_finsetSum]

theorem partialPoly_degree (a : ℕ → ℝ) (d : ℕ) :
    (partialPoly a d).natDegree ≤ d := by
  unfold partialPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le k).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

theorem partialPoly_admissible {a : ℕ → ℝ} (ha : PositiveCoeffs a)
    {d n : ℕ} (hd : d ≤ n) : Admissible (partialPoly a d) n := by
  refine ⟨(partialPoly_degree a d).trans hd, ?_⟩
  intro x hx
  rw [eval_partialPoly]
  exact ne_of_gt (zero_lt_one.trans_le (partialValue_ge_one ha d hx))

private theorem reciprocal_difference_small {a : ℕ → ℝ} (ha : PositiveCoeffs a)
    (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(realSeries a x)⁻¹-(partialValue a d x)⁻¹| ≤
      realSeries a x - partialValue a d x := by
  let p := partialValue a d x
  let g := realSeries a x
  have hp : 1 ≤ p := partialValue_ge_one ha d hx
  have hg : 1 ≤ g := realSeries_ge_one ha hx
  have hpg : p ≤ g := partialValue_le_realSeries ha d hx
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hg0 : 0 < g := zero_lt_one.trans_le hg
  change |g⁻¹-p⁻¹| ≤ g-p
  rw [abs_of_nonpos (sub_nonpos.mpr (inv_anti₀ hp0 hpg)), neg_sub]
  have heq : p⁻¹-g⁻¹ = (g-p)/(p*g) := by
    field_simp [ne_of_gt hp0, ne_of_gt hg0]
  rw [heq]
  have hprod : 1 ≤ p*g := by
    have h := mul_le_mul hp hg (by norm_num : 0 ≤ (1:ℝ)) hp0.le
    simpa using h
  exact div_le_self (sub_nonneg.mpr hpg) hprod

private theorem reciprocal_difference_le_inv {a : ℕ → ℝ} (ha : PositiveCoeffs a)
    (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(realSeries a x)⁻¹-(partialValue a d x)⁻¹| ≤ (partialValue a d x)⁻¹ := by
  have hp : 0 < partialValue a d x := zero_lt_one.trans_le (partialValue_ge_one ha d hx)
  have hg : 0 < realSeries a x := zero_lt_one.trans_le (realSeries_ge_one ha hx)
  rw [abs_of_nonpos (sub_nonpos.mpr
      (inv_anti₀ hp (partialValue_le_realSeries ha d hx))), neg_sub]
  exact sub_le_self _ (inv_nonneg.mpr hg.le)

theorem truncation_bound {a : ℕ → ℝ} (ha : PositiveCoeffs a) {d n : ℕ}
    (hd : d ≤ n) {R E : ℝ} (hR : 0 ≤ R) (_hE : 0 ≤ E)
    (htail : realSeries a R - partialValue a d R ≤ E)
    (hrec : (partialValue a d R)⁻¹ ≤ E) :
    approximationError (realSeries a) n ≤ ENNReal.ofReal E := by
  unfold approximationError
  refine iInf_le_of_le ⟨partialPoly a d, partialPoly_admissible ha hd⟩ ?_
  unfold errorEN
  refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
  rw [eval_partialPoly]
  have hx : 0 ≤ (x:ℝ) := x.property
  by_cases h : (x:ℝ) ≤ R
  · exact (reciprocal_difference_small ha d hx).trans
      ((realSeries_tail_mono ha d hx h).trans htail)
  · have hm := partialValue_mono_x (n:=d) ha hR (le_of_not_ge h)
    exact (reciprocal_difference_le_inv ha d hx).trans
      ((inv_anti₀ (zero_lt_one.trans_le (partialValue_ge_one ha d hR)) hm).trans hrec)

theorem approximationError_ne_top {a : ℕ → ℝ} (ha : PositiveCoeffs a) (n : ℕ) :
    approximationError (realSeries a) n ≠ ⊤ := by
  have hadm : Admissible (1 : Polynomial ℝ) n := by simp [Admissible]
  have hb : approximationError (realSeries a) n ≤ ENNReal.ofReal (1:ℝ) := by
    unfold approximationError
    refine iInf_le_of_le ⟨1,hadm⟩ ?_
    unfold errorEN
    refine iSup_le fun x => ENNReal.ofReal_le_ofReal ?_
    rw [Polynomial.eval_one, inv_one]
    have hg := realSeries_ge_one ha x.property
    have hi : (realSeries a (x:ℝ))⁻¹ ≤ 1 := by
      simpa using inv_anti₀ (show 0 < (1:ℝ) by norm_num) hg
    rw [abs_of_nonpos (sub_nonpos.mpr hi), neg_sub]
    exact sub_le_self _ (inv_nonneg.mpr (zero_le_one.trans hg))
  exact ne_of_lt (hb.trans_lt ENNReal.ofReal_lt_top)

end ErdosReddy1976
