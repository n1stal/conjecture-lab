module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
open Polynomial Real
namespace WangMomentSharp

theorem cheb_derivative_endpoint (p : ℝ[X]) (n : ℕ)
    (hd : p.degree ≤ n)
    (hb : ∀ x ∈ Set.Icc (-1) 1, |p.eval x| ≤ 1) :
    |p.derivative.eval 1| ≤ (n:ℝ)^2 := by
  have hpos := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k:=1) (x:=1) le_rfl hd hb
  simp only [Function.iterate_one, Polynomial.Chebyshev.derivative_T_eval_one, Int.cast_natCast] at hpos
  have hneg := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (P:=-p) (k:=1) (x:=1) le_rfl
    (by simpa only [degree_neg] using hd)
    (fun x hx=>by simpa only [eval_neg, abs_neg] using hb x hx)
  simp only [Function.iterate_one, Polynomial.Chebyshev.derivative_T_eval_one, Int.cast_natCast, derivative_neg, eval_neg] at hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

theorem cheb_outside (p : ℝ[X]) (n : ℕ) (θ : ℝ) (hθ : 1≤Real.cosh θ)
    (hd : p.degree ≤ n)
    (hb : ∀ x ∈ Set.Icc (-1) 1, |p.eval x| ≤ 1) :
    p.eval (Real.cosh θ) ≤ Real.cosh ((n:ℝ)*θ) := by
  have h := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (k:=0) hθ hd hb
  simpa only [Function.iterate_zero, id_eq, Polynomial.Chebyshev.T_real_cosh, Int.cast_natCast] using h

theorem affine_natDegree_le_one (a b : ℝ) :
    (C b * (X:ℝ[X]) + C a).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  have h : (C b * (X:ℝ[X])).natDegree ≤ (C b).natDegree + (X:ℝ[X]).natDegree := natDegree_mul_le
  simp only [natDegree_C, natDegree_X, zero_add] at h
  rw [natDegree_C, max_le_iff]
  exact ⟨h, Nat.zero_le 1⟩

theorem affine_endpoint (p : ℝ[X]) (n : ℕ) (a b M : ℝ)
    (hM : 0 < M) (hd : p.natDegree ≤ n)
    (hb : ∀ x ∈ Set.Icc (-1:ℝ) 1, |p.eval (a+b*x)| ≤ M) :
    |p.derivative.eval (a+b)| * |b| ≤ M*(n:ℝ)^2 := by
  let L : ℝ[X] := C b * X + C a
  let q : ℝ[X] := C M⁻¹ * p.comp L
  have hqdeg : q.natDegree ≤ n := by
    have hmul : (C M⁻¹ * p.comp L).natDegree ≤ (C M⁻¹).natDegree + (p.comp L).natDegree := natDegree_mul_le
    simp only [natDegree_C, zero_add] at hmul
    calc
      q.natDegree ≤ (p.comp L).natDegree := hmul
      _ ≤ p.natDegree*L.natDegree := natDegree_comp_le
      _ ≤ n*1 := Nat.mul_le_mul hd (affine_natDegree_le_one a b)
      _=n := Nat.mul_one _
  have hqd : q.degree ≤ n := (degree_le_natDegree.trans (by exact_mod_cast hqdeg))
  have hqb (x:ℝ) (hx:x∈Set.Icc (-1:ℝ) 1): |q.eval x|≤1 := by
    simp only [q,L,eval_mul,eval_C,eval_comp,eval_add,eval_X,abs_mul,abs_inv,abs_of_pos hM]
    have hh := hb x hx
    rw [show a+b*x=b*x+a by ring] at hh
    exact (inv_mul_le_one₀ hM).2 hh
  have h := cheb_derivative_endpoint q n hqd hqb
  have hcalc : q.derivative.eval 1 = M⁻¹ * (p.derivative.eval (a+b)*b) := by
    simp [q,L,derivative_mul,derivative_comp]
    rw [add_comm a b, mul_comm b _]
    exact Or.inl rfl
  rw [hcalc, abs_mul, abs_mul, abs_inv, abs_of_pos hM] at h
  have h' := mul_le_mul_of_nonneg_left h hM.le
  rwa [←mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at h'
/-- A Markov-type bound on [0,L] with a harmless factor two above sharp.
Choose the longer subinterval terminating at the derivative evaluation point. -/
theorem interval_derivative_bound (p:ℝ[X]) (n:ℕ) (L M:ℝ)
    (hL:0<L) (hM:0<M) (hd:p.natDegree≤n)
    (hb:∀ x∈Set.Icc 0 L, |p.eval x|≤M)
    (x:ℝ) (hx:x∈Set.Icc 0 L) :
    |p.derivative.eval x| * L≤4*M*(n:ℝ)^2 := by
  have hx0 := hx.1
  have hxL := hx.2
  by_cases hh : L/2≤x
  · have h := affine_endpoint p n (x/2) (x/2) M hM hd (fun t ht=>by
      apply hb
      rcases ht with ⟨ht0,ht1⟩
      constructor
      · nlinarith [mul_nonneg hx0 (show 0≤t+1 by linarith)]
      · nlinarith [mul_nonneg hx0 (show 0≤1-t by linarith)])
    rw [show x/2+x/2=x by ring, abs_of_nonneg (by linarith : 0≤x/2)] at h
    have h' := mul_le_mul_of_nonneg_left (show L≤4*(x/2) by linarith)
      (abs_nonneg (p.derivative.eval x))
    linarith
  · have h := affine_endpoint p n ((L+x)/2) ((x-L)/2) M hM hd (fun t ht=>by
      apply hb
      rcases ht with ⟨ht0,ht1⟩
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hxL) (show 0≤1-t by linarith)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hxL) (show 0≤t+1 by linarith)])
    rw [show (L+x)/2+(x-L)/2=x by ring, abs_of_nonpos (by linarith : (x-L)/2≤0)] at h
    have h' := mul_le_mul_of_nonneg_left (show L≤4*(-((x-L)/2)) by linarith)
      (abs_nonneg (p.derivative.eval x))
    linarith

#print axioms interval_derivative_bound
#print axioms cheb_outside
end WangMomentSharp
