module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section

namespace Erdos1976Origin

open Polynomial

def cutX : ℝ := 1 / 10^10
def eps : ℝ := 1 / 10^56

theorem cutX_pos : 0 < cutX := by norm_num [cutX]
theorem eps_pos : 0 < eps := by norm_num [eps]
theorem eps_cutX : eps = 10000 * cutX^6 := by norm_num [eps, cutX]

def D (z : ℂ) : ℂ := z - z^6 + 12 * (z^2-z^5) + 64 * (z^3-z^4)
def P (z : ℂ) : ℂ := 1-z^7+(eps : ℂ)*D z
def polynomialD : ℂ[X] := X-X^6 + C 12 * (X^2-X^5) + C 64 * (X^3-X^4)
def correction : ℂ[X] := 1 + C (eps : ℂ)*polynomialD
def witness : ℂ[X] := X^7-correction

@[simp] theorem eval_polynomialD (z : ℂ) : polynomialD.eval z = D z := by
  simp [polynomialD, D]

theorem eval_witness (z : ℂ) : witness.eval z = - P z := by
  simp [witness, correction, P] <;> ring

@[simp] theorem P_zero : P 0 = 1 := by simp [P, D]

private theorem polynomialD_natDegree : polynomialD.natDegree ≤ 6 := by
  unfold polynomialD
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_sub_le_of_le (m := 6) (n := 6)
      · norm_num
      · norm_num
    · apply (natDegree_C_mul_le _ _).trans
      apply natDegree_sub_le_of_le (m := 6) (n := 6) <;> norm_num
  · apply (natDegree_C_mul_le _ _).trans
    apply natDegree_sub_le_of_le (m := 6) (n := 6) <;> norm_num

private theorem correction_natDegree : correction.natDegree ≤ 6 := by
  unfold correction
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_C_mul_le _ _).trans polynomialD_natDegree

theorem witness_monic : witness.Monic := by
  unfold witness
  apply monic_X_pow_sub
  exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.2 (show correction.natDegree < 7 from lt_of_le_of_lt correction_natDegree (by decide)))

theorem witness_degree : witness.natDegree = 7 := by
  unfold witness
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simpa using lt_of_le_of_lt correction_natDegree (show 6 < 7 by decide)

/-- The real intermediate value theorem with strict endpoint signs. -/
theorem root_between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a ≤ b) (ha : f a < 0) (hb : 0 < f b) :
    ∃ u, a < u ∧ u < b ∧ f u = 0 := by
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc hab hf.continuousOn
    (show 0 ∈ Set.Icc (f a) (f b) from ⟨ha.le,hb.le⟩)
  refine ⟨u, lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_, hfu⟩
  · intro he
    subst u
    linarith
  · intro he
    subst u
    linarith

theorem root_between' {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a ≤ b) (ha : 0 < f a) (hb : f b < 0) :
    ∃ u, a < u ∧ u < b ∧ f u = 0 := by
  obtain ⟨u, hu, hv, he⟩ := root_between (f := fun x => -f x) hf.neg hab (by linarith) (by linarith)
  exact ⟨u,hu,hv,by linarith⟩

/-- An elementary cubic factorization from three distinct roots, over any field. -/
theorem cubic_factor {K : Type*} [Field K] (a b c u v w : K)
    (hu : u^3+a*u^2+b*u+c=0) (hv : v^3+a*v^2+b*v+c=0)
    (hw : w^3+a*w^2+b*w+c=0) (huv : u≠v) (huw : u≠w) (hvw : v≠w)
    (z : K) : z^3+a*z^2+b*z+c=(z-u)*(z-v)*(z-w) := by
  have factor_one (s : K) : s^3+a*s^2+b*s+c=(s-u)*(s^2+(a+u)*s+(b+a*u+u^2)) := by
    linear_combination hu
  have hv' : v^2+(a+u)*v+(b+a*u+u^2)=0 := by
    rw [factor_one] at hv
    exact (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr huv.symm)
  have hw' : w^2+(a+u)*w+(b+a*u+u^2)=0 := by
    rw [factor_one] at hw
    exact (mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr huw.symm)
  have hs0 : (v-w)*(v+w+a+u)=0 := by linear_combination hv' - hw'
  have hs : v+w+a+u=0 := (mul_eq_zero.mp hs0).resolve_left (sub_ne_zero.mpr hvw)
  have factor_two : z^2+(a+u)*z+(b+a*u+u^2)=(z-v)*(z-w) := by
    linear_combination hv' + (z-v)*hs
  rw [factor_one, factor_two, mul_assoc]

end Erdos1976Origin
