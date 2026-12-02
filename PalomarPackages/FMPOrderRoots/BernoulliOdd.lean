module
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
@[expose] public section
open Polynomial Finset
namespace FMPOrderRoots

noncomputable def prim (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ range (p.natDegree+1), monomial (k+1) (p.coeff k / (k+1 : ℕ))

theorem prim_derivative (p : ℝ[X]) : (prim p).derivative=p := by
  unfold prim
  rw [derivative_sum]
  simp only [derivative_monomial, Nat.add_sub_cancel]
  calc
    _ = ∑ k ∈ range (p.natDegree+1), monomial k (p.coeff k) := by
      apply sum_congr rfl
      intro k _
      rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    _ = p := p.as_sum_range.symm

@[simp] theorem prim_eval_zero (p : ℝ[X]) : (prim p).eval 0=0 := by
  simp [prim,eval_finsetSum,eval_monomial]

noncomputable def step (p : ℝ[X]) : ℝ[X] :=
  -(prim (prim p) - C ((prim (prim p)).eval 1)*X)

theorem step_derivative2 (p : ℝ[X]) : (step p).derivative.derivative = -p := by
  simp [step,prim_derivative]

@[simp] theorem step_eval_zero (p : ℝ[X]) : (step p).eval 0=0 := by simp [step]
@[simp] theorem step_eval_one (p : ℝ[X]) : (step p).eval 1=0 := by simp [step]

noncomputable def F : ℕ → ℝ[X]
  | 0 => C (1/2) - X
  | n+1 => step (F n)

@[simp] theorem F_succ_eval_zero (n : ℕ) : (F (n+1)).eval 0=0 := by simp [F]
@[simp] theorem F_succ_eval_one (n : ℕ) : (F (n+1)).eval 1=0 := by simp [F]
theorem F_succ_derivative2 (n : ℕ) : (F (n+1)).derivative.derivative = -(F n) := by
  exact step_derivative2 _

theorem eq_affine_of_derivative2_zero (p : ℝ[X]) (hp : p.derivative.derivative=0) :
    ∃ a b : ℝ, p=C a*X+C b := by
  let a := p.derivative.coeff 0
  have h : p.derivative = C a := eq_C_of_derivative_eq_zero hp
  have hd : (p-C a*X).derivative=0 := by simp [h]
  have hq := eq_C_of_derivative_eq_zero hd
  refine ⟨a,(p-C a*X).coeff 0,?_⟩
  linear_combination hq

theorem eq_of_deriv2_endpoints (p q : ℝ[X])
    (hd : p.derivative.derivative=q.derivative.derivative)
    (h0 : p.eval 0=q.eval 0) (h1 : p.eval 1=q.eval 1) : p=q := by
  obtain ⟨a,b,h⟩:=eq_affine_of_derivative2_zero (p-q) (by simp [hd])
  have h0' := congrArg (fun r:ℝ[X]=>r.eval 0) h
  have h1' := congrArg (fun r:ℝ[X]=>r.eval 1) h
  simp [h0] at h0'
  simp [h1] at h1'
  have hb : b=0 := h0'.symm
  have ha : a=0 := by linarith
  rw [ha,hb] at h
  exact sub_eq_zero.mp (by simpa using h)

theorem F_symm (n : ℕ) : (F n).comp (1-X) = -F n := by
  induction n with
  | zero =>
    simp only [F, sub_comp, C_comp, X_comp, neg_sub]
    rw [← map_one (C : ℝ →+* ℝ[X])]
    have h : C (1/2:ℝ) - C 1 = -C (1/2:ℝ) := by rw [← C_sub, ← C_neg]; norm_num
    linear_combination h
  | succ n ih =>
    apply eq_of_deriv2_endpoints
    · rw [derivative_comp_one_sub_X,derivative_neg,derivative_comp_one_sub_X,neg_neg,
        F_succ_derivative2,neg_comp,derivative_neg,derivative_neg,F_succ_derivative2,ih]
    · simp
    · simp

theorem F_symm_eval (n : ℕ) (x : ℝ) : (F n).eval (1-x) = -(F n).eval x := by
  simpa using congrArg (fun p:ℝ[X]=>p.eval x) (F_symm n)

theorem F_eval_half (n : ℕ) : (F n).eval (1/2)=0 := by
  have h:=F_symm_eval n (1/2)
  norm_num at h
  linarith

end FMPOrderRoots
