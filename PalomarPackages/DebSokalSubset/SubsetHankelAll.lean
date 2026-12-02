module
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace SubsetHankel
open Polynomial Finset

/-- The subset triangle of order p+1, in the recurrence of Deb–Sokal (1.14). -/
def S (p : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _+1, 0 => 0
  | n+1, k+1 => (k+1) * S p n (k+1) + (n+p*(k+1)).choose p * S p n k

noncomputable def row (p n : ℕ) : ℚ[X] :=
  ∑ k ∈ range (n+1), monomial k (S p n k : ℚ)

noncomputable def minor (p : ℕ) : ℚ[X] :=
  row p 1 * row p 3 * row p 5 + row p 2 * row p 3 * row p 4 +
    row p 2 * row p 3 * row p 4 - row p 1 * row p 4 * row p 4 -
    row p 2 * row p 2 * row p 5 - row p 3 * row p 3 * row p 3

/-- Coefficientwise total positivity of the infinite Hankel matrix. -/
def CHTP (p : ℕ) : Prop :=
  ∀ (m : ℕ) (I J : Fin m → ℕ), StrictMono I → StrictMono J →
    ∀ k : ℕ, 0 ≤ (Matrix.det (Matrix.of fun i j => row p (I i + J j))).coeff k

theorem minor_eq_det (p : ℕ) :
    minor p = Matrix.det (Matrix.of fun i j : Fin 3 => row p (i.val+1+j.val)) := by
  rw [Matrix.det_fin_three]
  simp [minor]
  ring

private theorem tripleCoeff (a b c : ℚ[X])
    (ha0 : a.coeff 0 = 0) (hb0 : b.coeff 0 = 0) (hc0 : c.coeff 0 = 0)
    (ha1 : a.coeff 1 = 1) (hb1 : b.coeff 1 = 1) (hc1 : c.coeff 1 = 1) :
    (a*b*c).coeff 5 = a.coeff 3 + b.coeff 3 + c.coeff 3 +
      a.coeff 2*b.coeff 2 + a.coeff 2*c.coeff 2 + b.coeff 2*c.coeff 2 := by
  have e0 : Finset.antidiagonal (0:ℕ) = {(0,0)} := by decide
  have e1 : Finset.antidiagonal (1:ℕ) = {(0,1),(1,0)} := by decide
  have e2 : Finset.antidiagonal (2:ℕ) = {(0,2),(1,1),(2,0)} := by decide
  have e3 : Finset.antidiagonal (3:ℕ) = {(0,3),(1,2),(2,1),(3,0)} := by decide
  have e4 : Finset.antidiagonal (4:ℕ) = {(0,4),(1,3),(2,2),(3,1),(4,0)} := by decide
  have e5 : Finset.antidiagonal (5:ℕ) = {(0,5),(1,4),(2,3),(3,2),(4,1),(5,0)} := by decide
  simp [Polynomial.coeff_mul,e0,e1,e2,e3,e4,e5,ha0,hb0,hc0,ha1,hb1,hc1]
  ring

private theorem row_coeff (p n k : ℕ) (hk : k ≤ n) :
    (row p n).coeff k = S p n k := by
  simp [row, Polynomial.coeff_monomial, Finsupp.single_apply, Nat.lt_succ_of_le hk]

private theorem row0 (p n : ℕ) : (row p (n+1)).coeff 0 = 0 := by
  rw [row_coeff _ _ _ (by omega)]
  simp [S]

private theorem S1 (p n : ℕ) : S p (n+1) 1 = 1 := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    change 1 * S p (n+1) 1 + (n+1+p*1).choose p * S p (n+1) 0 = 1
    rw [ih]
    simp [S]

private theorem row1 (p n : ℕ) : (row p (n+1)).coeff 1 = 1 := by
  rw [row_coeff _ _ _ (by omega)]
  exact_mod_cast S1 p n

private def B (p n : ℕ) : ℚ := ((n+2*p-1).choose p : ℚ)

private theorem row_two (p : ℕ) :
    (row p 1).coeff 2 = 0 ∧
    (row p 2).coeff 2 = B p 2 ∧
    (row p 3).coeff 2 = 2*B p 2 + B p 3 ∧
    (row p 4).coeff 2 = 4*B p 2 + 2*B p 3 + B p 4 ∧
    (row p 5).coeff 2 = 8*B p 2 + 4*B p 3 + 2*B p 4 + B p 5 := by
  have h1 : (row p 1).coeff 2 = 0 := by
    simp [row, Finset.sum_range_succ, Polynomial.coeff_monomial]
  rw [h1, row_coeff _ _ _ (by omega), row_coeff _ _ _ (by omega),
    row_coeff _ _ _ (by omega), row_coeff _ _ _ (by omega)]
  simp [S, B, Nat.mul_comm, Nat.add_comm]
  ring_nf; simp

private theorem minor_coeff (p : ℕ) :
    (minor p).coeff 5 = B p 3 * (B p 5 + 2*B p 2 + B p 3) - (B p 4 + B p 2)^2 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := row_two p
  simp only [minor, Polynomial.coeff_add, Polynomial.coeff_sub]
  repeat' rw [tripleCoeff]
  all_goals try solve | exact row0 p _ | exact row1 p _
  rw [h1,h2,h3,h4,h5]
  ring

private theorem choose_ratio (p n : ℕ) (hn : 1 ≤ n) :
    B p (n+1) = B p n * (n+2*(p:ℚ))/(n+(p:ℚ)) := by
  unfold B
  have h := Nat.choose_mul_succ_eq (n+2*p-1) p
  have h1 : n + 2*p - 1 + 1 = n+2*p := by omega
  have h2 : n + 1 + 2*p - 1 = n+2*p := by omega
  have h3 : n + 2*p - p = n+p := by omega
  rw [h1,h3] at h
  rw [h2]
  apply (eq_div_iff (by positivity : (n:ℚ)+(p:ℚ) ≠ 0)).2
  exact_mod_cast h.symm

/-- For every order p+1 at least 3, the coefficient of x^5 in the shifted
    3-by-3 Hankel minor of the row polynomials is strictly negative. -/
theorem subset_hankel_negative (p : ℕ) (hp : 2 ≤ p) :
    (minor p).coeff 5 < 0 := by
  rw [minor_coeff, choose_ratio p 4 (by omega), choose_ratio p 3 (by omega),
    choose_ratio p 2 (by omega)]
  have pos : 0 < B p 2 := by
    unfold B
    exact_mod_cast Nat.choose_pos (by omega : p ≤ 2+2*p-1)
  have identity :
      (B p 2 * ((2:ℚ)+2*p)/(2+p)) *
          ((B p 2 * ((2:ℚ)+2*p)/(2+p) * (3+2*p)/(3+p) * (4+2*p)/(4+p)) +
            2*B p 2 + B p 2 * ((2:ℚ)+2*p)/(2+p)) -
          (B p 2 * ((2:ℚ)+2*p)/(2+p) * (3+2*p)/(3+p) + B p 2)^2 =
      -(B p 2)^2 * ((p:ℚ)*(p-1)*(p^2+13*p+18))/((p+2)*(p+3)^2*(p+4)) := by
    field_simp
    ring
  norm_num only [Nat.cast_ofNat]
  rw [identity]
  have hpq : (2:ℚ) ≤ p := by exact_mod_cast hp
  have hpos : 0 < ((p:ℚ)*(p-1)*(p^2+13*p+18))/((p+2)*(p+3)^2*(p+4)) := by
    have : 0 < (p:ℚ)-1 := by linarith
    positivity
  have : 0 < (B p 2)^2 := by positivity
  have hn : 0 < (B p 2)^2 * (((p:ℚ)*(p-1)*(p^2+13*p+18))/((p+2)*(p+3)^2*(p+4))) := mul_pos this hpos
  rw [neg_mul, neg_div, mul_div_assoc]
  exact neg_neg_of_pos hn

/-- The unresolved negative direction of Deb–Sokal Conjecture 1.4(d). -/
theorem subset_not_CHTP (p : ℕ) (hp : 2 ≤ p) : ¬ CHTP p := by
  intro h
  have hdet := h 3 (fun i => i.val+1) (fun j => j.val)
    (by intro i j hij; simpa using Nat.add_lt_add_right hij 1)
    (by intro i j hij; exact hij) 5
  rw [← minor_eq_det] at hdet
  exact (not_lt_of_ge hdet) (subset_hankel_negative p hp)

#print axioms subset_not_CHTP
#print axioms subset_hankel_negative
end SubsetHankel
