module
public import DEF1978Count
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

@[expose] public section
namespace DezaErdosFrankl1978

private theorem shifted_two_small {m r : ℕ} (hm : 12*r+8≤m) :
    10*shiftedChoose m r 2≤shiftedChoose m r 1 := by
  by_cases h2 : 2≤r
  · have h1 : 1≤r := by omega
    simp only [shiftedChoose,ite_eq_left h1,ite_eq_left h2]
    let t := r-2
    have he : t+1=r-1 := by dsimp [t]; omega
    rw [← he]
    change 10*m.choose t≤m.choose (t+1)
    have hs : 10*(t+1)≤m-t := by dsimp [t]; omega
    apply Nat.le_of_mul_le_mul_right ?_ (by omega : 0<t+1)
    calc
      (10*m.choose t)*(t+1) = m.choose t*(10*(t+1)) := by ring
      _ ≤ m.choose t*(m-t) := Nat.mul_le_mul_left _ hs
      _ = m.choose (t+1)*(t+1) := (Nat.choose_succ_right_eq _ _).symm
  · simp [shiftedChoose,h2]

private theorem shifted_three_le_two {m r : ℕ} (hm : 12*r+8≤m) :
    shiftedChoose m r 3≤shiftedChoose m r 2 := by
  by_cases h3 : 3≤r
  · have h2 : 2≤r := by omega
    simp only [shiftedChoose,ite_eq_left h2,ite_eq_left h3]
    have hsmall : r-3<m/2 := by omega
    have h := Nat.choose_le_succ_of_lt_half_left hsmall
    have he : r-3+1=r-2 := by omega
    simpa only [he] using h
  · simp [shiftedChoose,h3]

theorem remainder_strict {m r : ℕ} (hr : 0<r) (hm : 12*r+8≤m) :
    2*(m+3).choose r < (family m r).card := by
  have h2 := shifted_two_small hm
  have h3 := shifted_three_le_two hm
  have hb := family_card_balance m r
  have hp : 0<shiftedChoose m r 1 := by
    rw [shiftedChoose,ite_eq_left (by omega : 1≤r)]
    exact Nat.choose_pos (by omega)
  omega

/-- Exact integer lower bound witnessing sharp remainder order, uniform
for every fixed positive r. The explicit positive coefficient C is
2*8^(r−1)*(r−1)!, so the excess is >= (8+2m)^(r−1)/C. -/
theorem remainder_power_lower {m r : ℕ} (hr : 0<r) (hm : 12*r+8≤m) :
    (8+2*m)^(r-1) ≤
      (2*8^(r-1)*(r-1).factorial) *
        ((family m r).card-2*(m+3).choose r) := by
  let s := r-1
  let gap := (family m r).card-2*(m+3).choose r
  have h2 := shifted_two_small hm
  have h3 := shifted_three_le_two hm
  have hb := family_card_balance m r
  have hsc : shiftedChoose m r 1=m.choose s := by
    simp only [shiftedChoose,ite_eq_left (by omega : 1≤r),s]
  rw [hsc] at h2 hb
  have hg : m.choose s≤2*gap := by dsimp [gap]; omega
  have hn : 8+2*m≤8*(m+1-s) := by dsimp [s]; omega
  change (8+2*m)^s≤(2*8^s*s.factorial)*gap
  calc
    _ ≤ (8*(m+1-s))^s := Nat.pow_le_pow_left hn s
    _ = 8^s*(m+1-s)^s := by rw [mul_pow]
    _ ≤ 8^s*m.descFactorial s :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial m s)
    _ = (8^s*s.factorial)*m.choose s := by
      rw [Nat.descFactorial_eq_factorial_mul_choose,mul_assoc]
    _ ≤ (8^s*s.factorial)*(2*gap) := Nat.mul_le_mul_left _ hg
    _ = _ := by ring

end DezaErdosFrankl1978
