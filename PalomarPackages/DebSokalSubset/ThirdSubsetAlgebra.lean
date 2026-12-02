module
public import SubsetHankelAll
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace ThirdSubset

/-- Literal third-order Stirling subset recurrence, Deb–Sokal (1.14). -/
def S : ℕ → ℕ → ℕ := SubsetHankel.S 2

theorem S_above (n k : ℕ) (h : n < k) : S n k = 0 := by
  induction n generalizing k with
  | zero => simp [S,SubsetHankel.S]; omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      change (k+1)*S n (k+1) + (n+2*(k+1)).choose 2*S n k = 0
      rw [ih _ (by omega), ih _ (by omega)]
      simp

theorem S_one (n : ℕ) : S (n+1) 1 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 1*S (n+1) 1 + (n+1+2*1).choose 2*S (n+1) 0 = 1
    rw [ih]
    simp [S,SubsetHankel.S]

theorem top_pos (n : ℕ) : 0 < S n n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 < (n+1)*S n (n+1) + (n+2*(n+1)).choose 2*S n n
    rw [S_above n (n+1) (by omega)]
    simp only [Nat.mul_zero, Nat.zero_add]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) ih

noncomputable def E (n j : ℕ) : ℝ := (S n (n-j) : ℝ) / S n n

private theorem cast_choose_two (m : ℕ) : (m.choose 2 : ℝ) = (m:ℝ)*((m:ℝ)-1)/2 := by
  cases m with
  | zero => norm_num
  | succ m =>
    have h := Nat.add_one_mul_choose_eq m 1
    simp only [Nat.choose_one_right] at h
    have h' : ((m:ℝ)+1)*(m:ℝ) = (((m+1).choose 2 : ℕ):ℝ)*2 := by exact_mod_cast h
    push_cast
    linarith [h']

private theorem E0 (n : ℕ) : E n 0 = 1 := by
  unfold E
  rw [Nat.sub_zero, div_self]
  exact_mod_cast (Nat.ne_of_gt (top_pos n))

private theorem E_succ (n j : ℕ) (hj : 1 ≤ j) (hn : j ≤ n) :
    E (n+1) j =
      (((n:ℝ)+1-j)*E n (j-1) +
       ((3*(n:ℝ)+2-2*j)*(3*(n:ℝ)+1-2*j)/2)*E n j) /
       ((3*(n:ℝ)+2)*(3*(n:ℝ)+1)/2) := by
  have hkj : n+1-j = (n-j)+1 := by omega
  have hprev2 : n-j+1 = n-(j-1) := by omega
  have htop : S (n+1) (n+1) = (n+2*(n+1)).choose 2*S n n := by
    change (n+1)*S n (n+1)+(n+2*(n+1)).choose 2*S n n = _
    rw [S_above _ _ (by omega)]
    simp
  have hnum : S (n+1) (n+1-j) =
      (n-j+1)*S n (n-j+1) + (n+2*(n-j+1)).choose 2*S n (n-j) := by
    rw [hkj]
    rfl
  unfold E
  rw [hnum, htop]
  push_cast
  rw [cast_choose_two, cast_choose_two]
  rw [show S n (n-j+1) = S n (n-(j-1)) by rw [hprev2]]
  push_cast [Nat.cast_sub hn]
  have hpos : (S n n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (top_pos n)
  have hz1 : (3*(n:ℝ)+2) ≠ 0 := by positivity
  have hz2 : (3*(n:ℝ)+1) ≠ 0 := by positivity
  field_simp (disch := first | assumption | positivity | linarith | nlinarith)
  ring

noncomputable def f1 (x : ℝ) := (x-1)/(2*(3*x-1))
noncomputable def f2 (x : ℝ) := (x-2)*(5*x-7)/(40*(3*x-2)*(3*x-1))
noncomputable def f3 (x : ℝ) := (x-3)*(x-2)*(5*x^2-21*x+20)/(80*(3*x-5)*(3*x-4)*(3*x-2)*(3*x-1))

theorem E_formulas (n : ℕ) (hn : 4 ≤ n) :
    E n 1 = f1 n ∧ E n 2 = f2 n ∧ E n 3 = f3 n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [E,S,SubsetHankel.S,f1,f2,f3,Nat.choose]
  | succ n hn ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    have hnreal : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hden : 0 < (3*(n:ℝ)+2)*(3*(n:ℝ)+1)/2 := by positivity
    have h1a : 0 < 3*(n:ℝ)-1 := by linarith
    have h2a : 0 < 3*(n:ℝ)-2 := by linarith
    have h3a : 0 < 3*(n:ℝ)-4 := by linarith
    have h4a : 0 < 3*(n:ℝ)-5 := by linarith
    have h5a : 0 < 3*((n:ℝ)+1)-1 := by linarith
    have h6a : 0 < 3*((n:ℝ)+1)-2 := by linarith
    have h7a : 0 < 3*((n:ℝ)+1)-4 := by linarith
    have h8a : 0 < 3*((n:ℝ)+1)-5 := by linarith
    constructor
    · rw [E_succ n 1 (by omega) (by omega), E0, h1]
      push_cast
      unfold f1
      field_simp (disch := first | assumption | positivity | linarith | nlinarith)
      ring
    constructor
    · rw [E_succ n 2 (by omega) (by omega)]
      norm_num only [Nat.reduceSub]
      rw [h1,h2]
      push_cast
      unfold f1 f2
      field_simp (disch := first | assumption | positivity | linarith | nlinarith)
      ring
    · rw [E_succ n 3 (by omega) (by omega)]
      norm_num only [Nat.reduceSub]
      rw [h2,h3]
      push_cast
      unfold f2 f3
      field_simp (disch := first | assumption | positivity | linarith | nlinarith)
      ring

noncomputable def newtonDet (a b c : ℝ) : ℝ :=
  a*(a^3-3*a*b+3*c) - (a^2-2*b)^2

theorem newton_negative (n : ℕ) (hn : 4 ≤ n) :
    newtonDet (E n 1) (E n 2) (E n 3) < 0 := by
  obtain ⟨h1,h2,h3⟩ := E_formulas n hn
  rw [h1,h2,h3]
  have hnreal : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h1a : 0 < 3*(n:ℝ)-1 := by linarith
  have h2a : 0 < 3*(n:ℝ)-2 := by linarith
  have h3a : 0 < 3*(n:ℝ)-4 := by linarith
  have h4a : 0 < 3*(n:ℝ)-5 := by linarith
  have eq : newtonDet (f1 n) (f2 n) (f3 n) =
    -((n:ℝ)-2)*(36*(n:ℝ)^4-222*(n:ℝ)^3+416*(n:ℝ)^2-277*(n:ℝ)+45) /
      (50*(3*(n:ℝ)-5)*(3*(n:ℝ)-4)*(3*(n:ℝ)-2)^2*(3*(n:ℝ)-1)^3) := by
    unfold newtonDet f1 f2 f3
    field_simp (disch := first | assumption | positivity | linarith | nlinarith)
    ring
  rw [eq]
  have expandq : 36*(n:ℝ)^4-222*(n:ℝ)^3+416*(n:ℝ)^2-277*(n:ℝ)+45 =
    36*((n:ℝ)-4)^4+354*((n:ℝ)-4)^3+1208*((n:ℝ)-4)^2+1611*((n:ℝ)-4)+601 := by ring
  rw [expandq]
  have hx : 0 ≤ (n:ℝ)-4 := by linarith
  have hy : 0 < (n:ℝ)-2 := by linarith
  have hq : 0 < 36*((n:ℝ)-4)^4+354*((n:ℝ)-4)^3+1208*((n:ℝ)-4)^2+1611*((n:ℝ)-4)+601 := by positivity
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hy) hq) (by positivity)
#print axioms newton_negative
end ThirdSubset
