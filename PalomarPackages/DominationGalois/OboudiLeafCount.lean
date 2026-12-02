module

public import OboudiFactor
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace OboudiTrace
open Polynomial
noncomputable section
set_option maxHeartbeats 0

def Shape (p:ℤ[X]) (s t:ℤ) : Prop :=
  p.coeff 0=1 ∧ p.coeff 1=s ∧ 2*p.coeff 2=s^2-t

theorem shape_mul {p q:ℤ[X]} {s t a b:ℤ} (hp:Shape p s t) (hq:Shape q a b) :
    Shape (p*q) (s+a) (t+b) := by
  rcases hp with ⟨hp0,hp1,hp2⟩
  rcases hq with ⟨hq0,hq1,hq2⟩
  constructor
  · simp [coeff_mul,hp0,hq0]
  constructor
  · simp [coeff_mul,Finset.Nat.antidiagonal_succ,hp0,hp1,hq0,hq1,add_comm]
  · rw [coeff_mul]
    simp [Finset.Nat.antidiagonal_succ,hp0,hp1,hq0,hq1]
    nlinarith

theorem shape_one : Shape 1 0 0 := by norm_num [Shape,coeff_one]

theorem shape_pow {p:ℤ[X]} {s t:ℤ} (hp:Shape p s t) (k:ℕ) :
    Shape (p^k) (k*s) (k*t) := by
  induction k with
  | zero => simpa using shape_one
  | succ k ih =>
    rw [pow_succ]
    convert shape_mul ih hp using 1 <;> push_cast <;> ring

theorem rev_pow (p:ℤ[X]) (k:ℕ) : reverse (p^k)=p.reverse^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,← C_1,reverse_C]
  | succ k ih => simp [pow_succ,ih]

theorem lin_shape : Shape (X+2:ℤ[X]).reverse 2 4 := by
  have h : (X+2:ℤ[X]).natDegree=1 := by
    change (X+C 2:ℤ[X]).natDegree=1
    exact natDegree_X_add_C 2
  norm_num [Shape,coeff_reverse,h,revAt,coeff_X,coeff_C]

theorem quad_shape : Shape (X^2+3*X+1:ℤ[X]).reverse 3 7 := by
  have h : (X^2+3*X+1:ℤ[X]).natDegree=2 := by compute_degree <;> norm_num
  norm_num [Shape,coeff_reverse,h,revAt,coeff_X,coeff_X_pow,coeff_C,coeff_one]

theorem leaf_count (P:ℤ[X]) (n γ u v ℓ:ℕ) (hn:2≤n) (hdeg:P.natDegree=n)
    (hn2:n=2*u+3*v)
    (hP:P=X^γ*(X+2)^u*(X^2+3*X+1)^v)
    (hcoeff:P.coeff (n-2)+(ℓ:ℤ)=(n.choose 2:ℕ)) :
    ℓ=u+2*v := by
  have hr : Shape P.reverse (2*u+3*v) (4*u+7*v) := by
    rw [hP,mul_assoc,reverse_X_pow_mul,reverse_mul_of_domain,rev_pow,rev_pow]
    convert shape_mul (shape_pow lin_shape u) (shape_pow quad_shape v) using 1 <;> ring
  have h2 := hr.2.2
  rw [coeff_reverse,hdeg,revAt_le hn] at h2
  have hchoose : (2:ℤ)*(n.choose 2:ℕ)=(n:ℤ)*((n:ℤ)-1) := by
    have hd := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
    have hn3 : n.choose 2 * 2=n*(n-1) := by rw [Nat.choose_two_right]; exact hd
    have hZ : (n.choose 2:ℤ)*2 = (n:ℤ)*((n:ℤ)-1) := by
      have hn4 : ((n.choose 2*2:ℕ):ℤ)=((n*(n-1):ℕ):ℤ) := congrArg (fun k:ℕ=>(k:ℤ)) hn3
      push_cast [Nat.cast_sub (by omega : 1≤n)] at hn4
      exact hn4
    linarith
  have hn2' : (n:ℤ)=2*u+3*v := by exact_mod_cast hn2
  have hresult : (ℓ:ℤ)=u+2*v := by nlinarith
  exact_mod_cast hresult

#print axioms leaf_count
end
end OboudiTrace
