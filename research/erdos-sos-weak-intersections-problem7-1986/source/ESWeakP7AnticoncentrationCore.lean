module
public import ESWeakP7Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
namespace ErdosSos1986.P7
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Unnormalised cosine characteristic function of finite independent signs. -/
theorem subset_cosine_sum (s : Finset α) (w : α → ℝ) (t b : ℝ) :
    (∑ X ∈ s.powerset, Real.cos (b + t * (2 * (∑ v ∈ X, w v) - ∑ v ∈ s, w v))) =
      (2:ℝ)^s.card * Real.cos b * ∏ v ∈ s, Real.cos (t * w v) := by
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have hn (X : Finset α) (hX : X ∈ s.powerset) : a ∉ X := fun hh =>
      ha (Finset.mem_powerset.mp hX hh)
    calc
      _ = (∑ X ∈ s.powerset, Real.cos ((b - t*w a) +
                t*(2*(∑ v ∈ X, w v) - ∑ v ∈ s, w v))) +
           (∑ X ∈ s.powerset, Real.cos ((b + t*w a) +
                t*(2*(∑ v ∈ X, w v) - ∑ v ∈ s, w v))) := by
        congr 1
        · apply Finset.sum_congr rfl; intro X hX
          rw [Finset.sum_insert ha]
          congr 1; ring
        · apply Finset.sum_congr rfl; intro X hX
          rw [Finset.sum_insert (hn X hX), Finset.sum_insert ha]
          congr 1; ring
      _ = _ := by
        rw [ih,ih, Finset.card_insert_of_notMem ha, Finset.prod_insert ha,
          Real.cos_sub, Real.cos_add, pow_succ]
        ring

lemma small_cos_product_factor {u : ℝ} (hu : |u| ≤ 1) :
    0 ≤ Real.cos u ∧ Real.cos u * (1 + u^2/8) ≤ 1 := by
  have hh := abs_le.mp hu
  have hs : u^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-u) (by linarith : 0 ≤ 1+u)]
  have hpi : Real.pi^2 ≤ 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le)
      (by linarith [Real.pi_pos] : 0 ≤ 4 + Real.pi)]
  have hc : (1:ℝ)/8 ≤ 2/Real.pi^2 := by
    apply (div_le_div_iff₀ (by norm_num) (sq_pos_of_pos Real.pi_pos)).mpr
    linarith
  have hb := Real.cos_le_one_sub_mul_cos_sq (x := u) (hu.trans (by linarith [Real.pi_gt_three]))
  have hcos : Real.cos u ≤ 1-u^2/8 := by
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg u)]
  constructor
  · have hl := Real.one_sub_sq_div_two_le_cos (x := u)
    linarith
  · have hx := mul_le_mul_of_nonneg_right hcos (by positivity : 0 ≤ 1+u^2/8)
    nlinarith [sq_nonneg (u^2)]

theorem cosine_product_reciprocal (s : Finset α) (g : α → ℝ)
    (hg : ∀ i ∈ s, |g i| ≤ 1) :
    0 ≤ ∏ i ∈ s, Real.cos (g i) ∧
    (∏ i ∈ s, Real.cos (g i)) * (1 + (∑ i ∈ s, (g i)^2)/8) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hga := small_cos_product_factor (hg a (Finset.mem_insert_self _ _))
    obtain ⟨hp0,hp⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    constructor
    · exact mul_nonneg hga.1 hp0
    · let A := (g a)^2
      let S := ∑ i ∈ s, (g i)^2
      let P := ∏ i ∈ s, Real.cos (g i)
      have hA : 0 ≤ A := sq_nonneg _
      have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hB : 0 ≤ P*(1+S/8) := mul_nonneg hp0 (by positivity)
      calc
        _ ≤ (Real.cos (g a)*P)*((1+A/8)*(1+S/8)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hga.1 hp0)
          change 1+(A+S)/8 ≤ _
          nlinarith [mul_nonneg hA hS]
        _ = (Real.cos (g a)*(1+A/8))*(P*(1+S/8)) := by ring
        _ ≤ 1*1 := mul_le_mul hga.2 hp hB (by norm_num)
        _ = 1 := by norm_num

/-- Finite Fejér positivity: there are no limiting integrals here. -/
lemma sum_cosine_difference_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, Real.cos (u i - u j) := by
  calc
    0 ≤ (∑ i, Real.cos (u i))^2 + (∑ i, Real.sin (u i))^2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = _ := by
      simp only [Real.cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]

end ErdosSos1986.P7
