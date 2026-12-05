module

public import SSBase
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SimonovitsSos

/-- The floor in a pencil's size cutoff is harmless at the chosen scale. -/
private theorem forty_div {n r : ℕ} (hr : 128 ≤ r) :
    (n/(r/20))*r ≤ 40*n := by
  have hrt : r ≤ 40*(r/20) := by omega
  calc
    (n/(r/20))*r ≤ (n/(r/20))*(40*(r/20)) :=
      Nat.mul_le_mul_left _ hrt
    _ = 40*((n/(r/20))*(r/20)) := by ac_rfl
    _ ≤ 40*n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self n (r/20))

/-- Small-set pencil count, after choosing a least member of size r. -/
theorem small_numeric {n r C : ℕ} (hr : 128 ≤ r) (hrq : r ≤ n.sqrt) :
    r*r*(C*(n.sqrt+1) + n/(r/20)) ≤ (C+100)*(n+1)*(n.sqrt+1) := by
  have hsq : r*r ≤ n := Nat.le_sqrt.mp hrq
  have hfirst : r*r*(C*(n.sqrt+1)) ≤ n*(C*(n.sqrt+1)) :=
    Nat.mul_le_mul_right _ hsq
  have hsecond : r*r*(n/(r/20)) ≤ 40*n*(n.sqrt+1) := by
    calc
      r*r*(n/(r/20)) = (n/(r/20))*r*r := by ac_rfl
      _ ≤ (40*n)*r := Nat.mul_le_mul_right _ (forty_div (n:=n) hr)
      _ ≤ (40*n)*(n.sqrt+1) := Nat.mul_le_mul_left _ (by omega)
  calc
    r*r*(C*(n.sqrt+1) + n/(r/20)) =
        r*r*(C*(n.sqrt+1)) + r*r*(n/(r/20)) := by rw [Nat.mul_add]
    _ ≤ n*(C*(n.sqrt+1)) + 40*n*(n.sqrt+1) := Nat.add_le_add hfirst hsecond
    _ = (C+40)*n*(n.sqrt+1) := by ring
    _ ≤ (C+100)*(n+1)*(n.sqrt+1) := by
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by omega) (Nat.le_succ _))

/-- Ordered two-point counting on the large rows. This bound cancels
the positive sqrt(n)(sqrt(n)-1) factor entirely over the integers. -/
theorem large_numeric {n C L : ℕ} (hq : 128 ≤ n.sqrt)
    (hh : L*(n.sqrt*(n.sqrt-1)) ≤
      n*n*(C*(n.sqrt+1)+n/(n.sqrt/20))) :
    L ≤ (20*C+1000)*(n+1)*(n.sqrt+1) := by
  let q := n.sqrt
  change 128 ≤ q at hq
  change L*(q*(q-1)) ≤ n*n*(C*(q+1)+n/(q/20)) at hh
  have hq0 : 0 < q := by omega
  have hq2 : 2*q ≤ q*q := Nat.mul_le_mul_right q (by omega)
  have hroot : n ≤ q*q + q + q := Nat.sqrt_le_add n
  have hn : n ≤ 2*(q*q) := by omega
  have hqd : q*q ≤ 2*(q*(q-1)) := by
    calc
      q*q ≤ q*(2*(q-1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(q*(q-1)) := by ac_rfl
  have hnd : n ≤ 4*(q*(q-1)) := by omega
  have hdivq : (n/(q/20))*q ≤ (80*q)*q := by
    calc
      (n/(q/20))*q ≤ 40*n := forty_div hq
      _ ≤ 40*(2*(q*q)) := Nat.mul_le_mul_left _ hn
      _ = (80*q)*q := by ring
  have hdiv : n/(q/20) ≤ 80*q := Nat.le_of_mul_le_mul_right hdivq hq0
  have hX : C*(q+1)+n/(q/20) ≤ (C+80)*(q+1) := by
    calc
      C*(q+1)+n/(q/20) ≤ C*(q+1)+80*(q+1) := by
        apply Nat.add_le_add_left
        exact hdiv.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
      _ = (C+80)*(q+1) := by rw [Nat.add_mul]
  have hright : n*n*(C*(q+1)+n/(q/20)) ≤
      ((4*(C+80))*n*(q+1))*(q*(q-1)) := by
    calc
      n*n*(C*(q+1)+n/(q/20)) ≤ n*n*((C+80)*(q+1)) :=
        Nat.mul_le_mul_left _ hX
      _ = ((C+80)*n*(q+1))*n := by ac_rfl
      _ ≤ ((C+80)*n*(q+1))*(4*(q*(q-1))) :=
        Nat.mul_le_mul_left _ hnd
      _ = ((4*(C+80))*n*(q+1))*(q*(q-1)) := by ac_rfl
  have hdpos : 0 < q*(q-1) := Nat.mul_pos hq0 (by omega)
  have hL := Nat.le_of_mul_le_mul_right (hh.trans hright) hdpos
  change L ≤ (20*C+1000)*(n+1)*(q+1)
  exact hL.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (by omega : 4*(C+80) ≤ 20*C+1000) (Nat.le_succ _)))

#print axioms small_numeric
#print axioms large_numeric
end SimonovitsSos
