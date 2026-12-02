module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace DoubleStarBounds
noncomputable section
open Classical

/-- Integer ceiling of n/h for h>0. -/
def ceil (n h : ℕ) : ℕ := (n+h-1)/h

/-- Each rounded Kneser lower-bound candidate in Theorem 6.4. -/
def lowerCandidate (a b h : ℕ) : ℕ :=
  h*(2*ceil (a+b) h-1+ceil a h+ceil b h)

/-- The elementary construction bound of Theorem 6.1. -/
def constructionBound (a b : ℕ) : ℕ :=
  min (3*(a+b)-Nat.gcd a b) (5*max a b)

def LowerValues (a b : ℕ) (n : ℕ) : Prop :=
  ∃ h, 1≤h ∧ h≤a+b-1 ∧ lowerCandidate a b h=n

def UpperValues (a b : ℕ) (n : ℕ) : Prop :=
  ∃ A B, a≤A ∧ b≤B ∧ constructionBound A B=n

theorem lower_nonempty {a b : ℕ} (ha:0<a) (hb:0<b) :
    ∃ n, LowerValues a b n := ⟨lowerCandidate a b 1,1,le_rfl,by omega,rfl⟩

theorem upper_nonempty (a b : ℕ) : ∃ n, UpperValues a b n :=
  ⟨constructionBound a b,a,b,le_rfl,le_rfl,rfl⟩

/-- The minimum in Theorem 6.4, with a harmless default off its positive domain. -/
def Lstar (a b : ℕ) : ℕ :=
  if h : 0<a ∧ 0<b then Nat.find (lower_nonempty h.1 h.2) else 0

/-- The monotone upper envelope in Theorem 6.8. -/
def U (a b : ℕ) : ℕ := Nat.find (upper_nonempty a b)


theorem rounded_bounds_equal (a b:ℕ) (ha:0<a) (hb:0<b) :
    Lstar a b=U a b := by
  sorry

end
end DoubleStarBounds
