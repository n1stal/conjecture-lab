module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
open MeasureTheory Polynomial Finset
open scoped BigOperators
namespace WangMomentSharp

/-- Signed monomial orthogonality annihilates every polynomial of smaller degree. -/
theorem annihilator_polynomial (μ : Measure ℝ) (s : ℝ → ℝ) (k : ℕ)
    (hint : ∀ j < k, Integrable (fun x => x^j*s x) μ)
    (hzero : ∀ j < k, (∫ x, x^j*s x ∂μ) = 0)
    (p : ℝ[X]) (hp : p.natDegree < k) :
    (∫ x, p.eval x * s x ∂μ) = 0 := by
  have hfun : (fun x => p.eval x * s x) =
      fun x => ∑ j ∈ range k, p.coeff j * (x^j*s x) := by
    funext x
    rw [Polynomial.eval_eq_sum_range' hp, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hfun, integral_finsetSum]
  · simp only [integral_const_mul]
    exact Finset.sum_eq_zero fun i hi => by rw [hzero i (mem_range.mp hi), mul_zero]
  · intro i hi
    exact (hint i (mem_range.mp hi)).const_mul _

/-- An exact signed-tail annihilator implies the residual polynomial minimizes
weighted L1 among all monic polynomials of the same degree. The weight is
absorbed into the measure; the sign constraint may hold almost everywhere. -/
theorem monic_weighted_l1_min (μ : Measure ℝ) (s : ℝ → ℝ)
    (k : ℕ) (hk : k ≠ 0) (p q : ℝ[X])
    (hp : p.Monic) (hq : q.Monic) (hpd : p.natDegree = k) (hqd : q.natDegree = k)
    (hs : ∀ᵐ x ∂μ, |s x| ≤ 1)
    (hsgn : ∀ᵐ x ∂μ, p.eval x * s x = |p.eval x|)
    (hint : ∀ j < k, Integrable (fun x => x^j*s x) μ)
    (hzero : ∀ j < k, (∫ x, x^j*s x ∂μ) = 0)
    (hip : Integrable (fun x => p.eval x*s x) μ)
    (hiq : Integrable (fun x => q.eval x*s x) μ)
    (habsq : Integrable (fun x => |q.eval x|) μ) :
    (∫ x, |p.eval x| ∂μ) ≤ ∫ x, |q.eval x| ∂μ := by
  have hPQ : (q-p).natDegree < k := by
    by_cases h : q-p = 0
    · simpa [h] using Nat.pos_of_ne_zero hk
    · apply (Polynomial.natDegree_lt_iff_degree_lt h).2
      have hd : q.degree = p.degree := by
        rw [Polynomial.degree_eq_natDegree hq.ne_zero, Polynomial.degree_eq_natDegree hp.ne_zero, hqd, hpd]
      have hlt := Polynomial.degree_sub_lt_left hd hq.ne_zero (hq.trans hp.symm)
      rw [Polynomial.degree_eq_natDegree hq.ne_zero, hqd] at hlt
      exact hlt
  have hAnn := annihilator_polynomial μ s k hint hzero (q-p) hPQ
  have hfun : (fun x => (q-p).eval x*s x) =
      (fun x => q.eval x*s x) - (fun x => p.eval x*s x) := by
    funext x
    simp only [Polynomial.eval_sub, Pi.sub_apply]
    ring
  rw [hfun, integral_sub' hiq hip] at hAnn
  have hmono : (∫ x, q.eval x*s x ∂μ) ≤ ∫ x, |q.eval x| ∂μ := by
    apply integral_mono_ae hiq habsq
    filter_upwards [hs] with x hx
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hx)
  have heq := integral_congr_ae hsgn
  linarith
#print axioms monic_weighted_l1_min
end WangMomentSharp
