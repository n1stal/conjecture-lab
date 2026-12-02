module
public import BernoulliOdd
public import Mathlib.Data.Nat.Factorial.Basic
@[expose] public section
open Polynomial Finset
namespace FMPOrderRoots

noncomputable def delta (p : ℝ[X]) : ℝ[X] := p.comp (X+1)-p

theorem delta_deriv2 (p : ℝ[X]) :
    (delta p).derivative.derivative = delta p.derivative.derivative := by
  simp [delta,derivative_comp]

theorem delta_eval (p : ℝ[X]) (x : ℝ) : (delta p).eval x=p.eval (x+1)-p.eval x := by
  simp [delta]

theorem delta_F_even (n : ℕ) (x : ℝ) : (delta (F n)).eval (-x)=(delta (F n)).eval x := by
  rw [delta_eval,delta_eval]
  have h1:=F_symm_eval n x
  have h2:=F_symm_eval n (x+1)
  rw [show 1-(x+1)= -x by ring] at h2
  rw [show -x+1=1-x by ring,h1,h2]
  ring

noncomputable def difCoeff (n : ℕ) : ℝ := (-1:ℝ)^(n+1)/(Nat.factorial (2*n):ℝ)

theorem difCoeff_step (n : ℕ) :
    difCoeff (n+1) * (2*(n+1):ℕ) * (2*(n+1)-1:ℕ) = -difCoeff n := by
  unfold difCoeff
  rw [show 2*(n+1)=2*n+1+1 by omega,
      show 2*n+1+1-1=2*n+1 by omega,
      Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n),
      Nat.cast_mul,Nat.cast_mul,pow_succ]
  push_cast
  have h : (Nat.factorial (2*n):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

theorem delta_F (n : ℕ) : delta (F n)=C (difCoeff n)*X^(2*n) := by
  induction n with
  | zero => simp [F,delta,difCoeff,sub_eq_add_neg]; ring
  | succ n ih =>
    let r:=delta (F (n+1))-C (difCoeff (n+1))*X^(2*(n+1))
    have hD : r.derivative.derivative=0 := by
      unfold r
      rw [derivative_sub,derivative_sub,delta_deriv2,F_succ_derivative2]
      have hneg : delta (-F n) = -delta (F n) := by simp [delta]; ring
      rw [hneg,ih,derivative_C_mul_X_pow,derivative_C_mul_X_pow,
        show 2*(n+1)-1-1=2*n by omega,difCoeff_step]
      simp
    obtain ⟨a,b,hab⟩:=eq_affine_of_derivative2_zero r hD
    have hz : r.eval 0=0 := by
      dsimp [r]
      rw [eval_sub,delta_eval]
      simp [show 2*(n+1)≠0 by omega]
    have hb : b=0 := by simpa [hab] using hz
    have hsym : r.eval (-1)=r.eval 1 := by
      dsimp [r]
      rw [eval_sub,eval_sub,delta_F_even]
      simp [pow_mul]
    rw [hab] at hsym
    simp at hsym
    have ha : a=0 := by linarith
    rw [ha,hb] at hab
    apply sub_eq_zero.mp
    simpa [r] using hab

noncomputable def starPoly (n : ℕ) : ℝ[X] := X^(2*n)-C (Nat.factorial (2*n):ℝ)*F n

theorem star_eval (n : ℕ) (hn : 0<n) (he : Even n) (q : ℕ) :
    (starPoly n).eval (q:ℝ) = ∑ j ∈ range q, ((j+1:ℕ):ℝ)^(2*n) := by
  have hc : difCoeff n = -1/(Nat.factorial (2*n):ℝ) := by
    rcases he with ⟨k,rfl⟩
    simp [difCoeff,← two_mul,pow_succ,pow_mul]
  have hfac : (Nat.factorial (2*n):ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdiff (x : ℝ) : (F n).eval (x+1)-(F n).eval x = - x^(2*n)/(Nat.factorial (2*n):ℝ) := by
    have h:=congrArg (fun p:ℝ[X]=>p.eval x) (delta_F n)
    rw [delta_eval,hc,eval_mul,eval_C,eval_pow,eval_X] at h
    calc
      _ = (-1/(Nat.factorial (2*n):ℝ))*x^(2*n) := h
      _ = _ := by ring
  induction q with
  | zero =>
    have h0 : (F n).eval 0=0 := by
      obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp
    simp [starPoly,h0,show 2*n≠0 by omega]
  | succ q ih =>
    rw [sum_range_succ,← ih]
    have d:=hdiff (q:ℝ)
    simp only [starPoly,eval_sub,eval_pow,eval_X,eval_mul,eval_C,Nat.cast_succ]
    field_simp at d
    nlinarith

end FMPOrderRoots
