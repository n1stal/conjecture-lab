module
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.Order.Ring.Int
@[expose] public section
namespace SunAdjacentClaim

def adjacentProductSum (l:List ℕ):ℤ :=
  (List.zipWith (fun a b:ℕ=>(a:ℤ)*b) l l.tail).sum

def minimumScore (n:ℕ):ℤ := ((n:ℤ)^3+2*n)/6
def maximumScore (n:ℕ):ℤ := (2*(n:ℤ)^3+3*(n:ℤ)^2-11*n+6)/6


theorem sun_conjecture_4_8_i (n:ℕ)(hn:1<n):
    ∃ l:List ℕ,l.Perm (List.range' 1 n) ∧ ∃ m:ℕ,adjacentProductSum l=(2:ℤ)^m+1 := by sorry

theorem adjacency_spectrum (n:ℕ)(hn:6≤n)(s:ℤ):
    (∃ l:List ℕ,l.Perm (List.range' 1 n)∧adjacentProductSum l=s) ↔ minimumScore n≤s ∧ s≤maximumScore n := by sorry

theorem sun_conjecture_4_8_ii_at_most_one (n:ℕ)(hn:2≤n)(i j:ℕ)
    (hi:∃ l:List ℕ,l.Perm (List.range' 1 n)∧l.getLast?=some n∧adjacentProductSum l=(2:ℤ)^i)
    (hj:∃ l:List ℕ,l.Perm (List.range' 1 n)∧l.getLast?=some n∧adjacentProductSum l=(2:ℤ)^j):i=j := by sorry

end SunAdjacentClaim
