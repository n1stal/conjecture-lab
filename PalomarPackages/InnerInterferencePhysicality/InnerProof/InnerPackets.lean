module

/- Source-only draft; actual compact smooth normalized packets, not a discrete model. -/
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Ring.Basic

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

noncomputable section
open MeasureTheory Set Function Metric
open scoped ContDiff Topology

namespace InnerInterference

abbrev Phase := ℝ × ℝ

/-- Explicit compact smooth bump using Mathlib's real smooth transition.
No finite-dimensional bump-function typeclass or bundled Schwartz space. -/
def rawBump (x : ℝ) : ℝ := Real.smoothTransition (1-x^2)

theorem rawBump_smooth : ContDiff ℝ ∞ rawBump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem rawBump_zero {x : ℝ} (hx : 1 ≤ |x|) : rawBump x=0 := by
  unfold rawBump
  apply Real.smoothTransition.zero_of_nonpos
  have he : 0 ≤ (|x|-1)*(|x|+1) := mul_nonneg (sub_nonneg.2 hx) (add_nonneg (abs_nonneg x) zero_le_one)
  nlinarith [sq_abs x]

theorem rawBump_compact : HasCompactSupport rawBump := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ) 1)
  intro x hx
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
  by_contra! h
  exact hx (rawBump_zero h.le)

def bumpNormSq : ℝ := ∫ x : ℝ, rawBump x ^ 2

theorem rawBump_at_zero : rawBump 0 = 1 := by
  simp [rawBump, Real.smoothTransition.one]

theorem bumpNormSq_pos : 0 < bumpNormSq := by
  unfold bumpNormSq
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (0 : ℝ))
  · exact rawBump_smooth.continuous.pow 2
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ) 1)
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
    by_contra! h
    exact hx (by change rawBump x ^ 2 = 0; rw [rawBump_zero h.le]; norm_num)
  · intro x
    exact sq_nonneg (rawBump x)
  · rw [rawBump_at_zero]
    norm_num

def bump (x : ℝ) : ℝ := rawBump x / Real.sqrt bumpNormSq

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  rawBump_smooth.div_const _

theorem bump_zero {x : ℝ} (hx : 1 ≤ |x|) : bump x = 0 := by
  unfold bump
  rw [rawBump_zero hx,zero_div]

theorem bump_norm : (∫ x : ℝ, bump x ^ 2) = 1 := by
  calc
    (∫ x : ℝ, bump x ^ 2) =
        (Real.sqrt bumpNormSq ^ 2)⁻¹ * bumpNormSq := by
      have he : ∀ x : ℝ, bump x ^ 2 =
          (Real.sqrt bumpNormSq ^ 2)⁻¹ * rawBump x ^ 2 := by
        intro x
        rw [bump, div_pow, div_eq_mul_inv]
        ring
      simp_rw [he]
      rw [integral_const_mul]
      rfl
    _ = 1 := by
      rw [Real.sq_sqrt bumpNormSq_pos.le]
      exact inv_mul_cancel₀ bumpNormSq_pos.ne'

/-- Three packets. Unordered pair-sums 0,10,20,30,40,60 are all distinct. -/
def center (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then 10 else 30

def packet (i : Fin 3) (x : ℝ) : ℝ := bump (x - center i)

theorem packet_smooth (i : Fin 3) : ContDiff ℝ ∞ (packet i) :=
  bump_smooth.comp (contDiff_id.sub contDiff_const)

theorem packet_zero (i : Fin 3) {x : ℝ} (hx : 1 ≤ |x-center i|) :
    packet i x = 0 := bump_zero hx

theorem packet_compact (i : Fin 3) : HasCompactSupport (packet i) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (center i) 1)
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq]
  by_contra! h
  exact hx (packet_zero i h.le)

theorem centers_sep (i j : Fin 3) (hij : i ≠ j) :
    2 ≤ |center i - center j| := by
  fin_cases i <;> fin_cases j <;> norm_num [center] at *

theorem packet_disjoint {i j : Fin 3} (hij : i ≠ j) (x : ℝ) :
    packet i x * packet j x = 0 := by
  by_contra h
  have hi : |x-center i| < 1 := by
    by_contra! hb
    exact h (by rw [packet_zero i hb, zero_mul])
  have hj : |x-center j| < 1 := by
    by_contra! hb
    exact h (by rw [packet_zero j hb, mul_zero])
  have ht := abs_sub_le (center i) x (center j)
  rw [abs_sub_comm (center i) x] at ht
  linarith [centers_sep i j hij]

theorem packet_norm (i : Fin 3) :
    (∫ x : ℝ, packet i x ^ 2) = 1 := by
  calc
    _ = ∫ x : ℝ, bump x ^ 2 := by
      unfold packet
      simp_rw [sub_eq_add_neg]
      exact integral_add_right_eq_self (fun x : ℝ => bump x ^ 2) (-center i)
    _ = 1 := bump_norm

theorem packet_orthogonal (i j : Fin 3) :
    (∫ x : ℝ, packet i x * packet j x) = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simpa [pow_two] using packet_norm i
  · simp only [ite_eq_right h]
    simp_rw [packet_disjoint h]
    simp

theorem packet_dot_integrable (i j : Fin 3) :
    Integrable (fun x : ℝ => packet i x * packet j x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (packet_smooth i).continuous.mul (packet_smooth j).continuous
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (center i) 1)
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq]
    by_contra! h
    exact hx (by change packet i x * packet j x = 0; rw [packet_zero i h.le,zero_mul])

/-- Separation of actual position strips. -/
theorem center_pair_sep (i j k l : Fin 3)
    (h : ¬ ((i=k ∧ j=l) ∨ (i=l ∧ j=k))) :
    2 ≤ |(center i+center j)/2-(center k+center l)/2| := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [center] at *

end InnerInterference
