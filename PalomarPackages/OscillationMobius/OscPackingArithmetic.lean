module
public import OscDivisor
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Oscillation
open scoped BigOperators

def D (a m : ℕ) : ℤ := (m/a:ℕ)
def indD (a m : ℕ) : ℤ := if a∣m then 1 else 0

theorem div_step (a m : ℕ) (hm:0<m) :
    D a m - D a (m-1) = indD a m := by
  have hm' : m-1+1=m := by omega
  have h := @Nat.succ_div (m-1) a
  rw [hm'] at h
  unfold D indD
  by_cases hd:a∣m <;> simp [hd] at h ⊢ <;> omega

/-- Combined coefficient of the two phase-specific even-length pieces in an
even host, or the two odd-length pieces in an odd host. -/
theorem staggered (a m : ℕ) (hm:2≤m) :
    D a (m+1)-D a m-D a (m-1)+D a (m-2)
      = indD a (m+1)-indD a (m-1) := by
  have h1:=div_step a (m+1) (by omega)
  have h2:=div_step a (m-1) (by omega)
  have h1' : m+1-1=m := by omega
  have h2' : m-1-1=m-2 := by omega
  rw [h1'] at h1
  rw [h2'] at h2
  omega

/-- Combined coefficient of both phases when their packing costs agree. -/
theorem sameCost (a m : ℕ) (hm:2≤m) :
    2*(D a m-2*D a (m-1)+D a (m-2))
      = 2*(indD a m-indD a (m-1)) := by
  have h1:=div_step a m (by omega)
  have h2:=div_step a (m-1) (by omega)
  have h2' : m-1-1=m-2 := by omega
  rw [h2'] at h2
  omega

/-- The single shape 21 has minimum path packing length 3r−1. -/
theorem edgeCoeff (N : ℕ) (hN:3≤N) :
    D 3 (N+1)-2*D 3 (N-1)+D 3 (N-3) = c2 N := by
  unfold D c2
  have hr : N%3=0 ∨ N%3=1 ∨ N%3=2 := by omega
  rcases hr with hr|hr|hr <;> split_ifs <;> omega

theorem divisorSum_indicator (f : ℕ→ℤ) (m : ℕ) :
    divisorSum f m = ∑ a ∈ (Finset.range (m+1)).filter (fun a => 0<a), indD a m*f a := by
  rw [divisorSum]
  have h : (Finset.range (m+1)).filter (fun a => 0<a ∧ a∣m) =
      ((Finset.range (m+1)).filter (fun a => 0<a)).filter (fun a => a∣m) := by
    ext x; simp; tauto
  rw [h,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hd:a∣m <;> simp [hd,indD]

#print axioms staggered
#print axioms sameCost
#print axioms edgeCoeff
#print axioms divisorSum_indicator
end Oscillation
