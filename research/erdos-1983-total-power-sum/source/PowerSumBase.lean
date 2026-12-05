module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Erdos1983PowerSum
open Polynomial Finset
open scoped BigOperators Classical

/-- Actual power sums of an n-tuple, including multiplicity and zero entries. -/
def powerSum {n : ℕ} (z : Fin n→ℂ) (k : ℕ) : ℂ := ∑ i,z i^k

/-- The printed problem asks for the total of the first n moduli, not their maximum. -/
def powerTotal {n : ℕ} (z : Fin n→ℂ) : ℝ :=
  ∑ k∈Finset.range n, ‖powerSum z (k+1)‖

/-- Normalized strict domains from the original 1983 question. The marked
unit coordinate can be any coordinate, by permutation and common rotation. -/
def Inside {n : ℕ} (z : Fin n→ℂ) : Prop :=
  ∃ i : Fin n, z i=1 ∧ ∀ j : Fin n, j≠i→‖z j‖<1

def Outside {n : ℕ} (z : Fin n→ℂ) : Prop :=
  ∃ i : Fin n, z i=1 ∧ ∀ j : Fin n, j≠i→1<‖z j‖

/-- It is constant 1 at the origin even when zero entries lower the degree. -/
def recipPolynomial {n : ℕ} (z : Fin n→ℂ) : ℂ[X] :=
  ∏ i, (1-C (z i)*X)

def sumDerivative {n : ℕ} (z : Fin n→ℂ) : ℂ[X] :=
  ∑ k∈Finset.range n, C (powerSum z (k+1))*X^k

theorem powerTotal_nonneg {n : ℕ} (z : Fin n→ℂ) : 0≤powerTotal z :=
  Finset.sum_nonneg fun _ _=>norm_nonneg _

theorem recipPolynomial_degree {n : ℕ} (z : Fin n→ℂ) :
    (recipPolynomial z).natDegree≤n := by
  unfold recipPolynomial
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ i : Fin n, (1:ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      exact (natDegree_sub_le _ _).trans (max_le (by simp)
        (by simpa using (natDegree_C_mul_X_pow_le (z i) 1)))
    _ = n := by simp

theorem recipPolynomial_eval {n : ℕ} (z : Fin n→ℂ) (w : ℂ) :
    (recipPolynomial z).eval w=∏ i, (1-z i*w) := by
  simp [recipPolynomial,eval_prod,eval_sub,eval_mul]

theorem recipPolynomial_coeff_zero {n : ℕ} (z : Fin n→ℂ) :
    (recipPolynomial z).coeff 0=1 := by
  rw [coeff_zero_eq_eval_zero,recipPolynomial_eval]
  simp

theorem recipPolynomial_eval_coeffs {n : ℕ} (z : Fin n→ℂ) (w : ℂ) :
    (recipPolynomial z).eval w=
      ∑ j∈Finset.range (n+1), (recipPolynomial z).coeff j*w^j :=
  eval_eq_sum_range' (Nat.lt_succ_iff.mpr (recipPolynomial_degree z)) w

theorem recipPolynomial_eval_of_ne_zero {n : ℕ} (z : Fin n→ℂ) (i : Fin n)
    (hi : z i≠0) : (recipPolynomial z).eval ((z i)⁻¹)=0 := by
  rw [recipPolynomial_eval]
  apply Finset.prod_eq_zero (mem_univ i)
  rw [mul_inv_cancel₀ hi,sub_self]

theorem recipPolynomial_eval_one {n : ℕ} (z : Fin n→ℂ) (h : ∃i,z i=1) :
    (recipPolynomial z).eval 1=0 := by
  obtain ⟨i,hi⟩:=h
  rw [recipPolynomial_eval]
  apply Finset.prod_eq_zero (mem_univ i)
  simp [hi]

theorem powerSum_scale {n : ℕ} (z : Fin n→ℂ) (a : ℂ) (k : ℕ) :
    powerSum (fun i=>a*z i) k=a^k*powerSum z k := by
  unfold powerSum
  simp_rw [mul_pow,Finset.mul_sum]

theorem powerTotal_rotate {n : ℕ} (z : Fin n→ℂ) {a : ℂ} (ha : ‖a‖=1) :
    powerTotal (fun i=>a*z i)=powerTotal z := by
  unfold powerTotal
  simp_rw [powerSum_scale,norm_mul,norm_pow,ha,one_pow,one_mul]

end Erdos1983PowerSum
