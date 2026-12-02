module
public import Statement
public import Endpoint
@[expose] public section
namespace SunAdjacentClaim

theorem adjacentProductSum_eq (l:List ℕ):adjacentProductSum l=SunAdjacent.score l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>
      change (a:ℤ)*b+adjacentProductSum (b::l)=SunAdjacent.score (a::b::l)
      rw [ih]
      rfl

theorem sun_conjecture_4_8_i (n:ℕ)(hn:1<n):
    ∃ l:List ℕ,l.Perm (List.range' 1 n) ∧ ∃ m:ℕ,adjacentProductSum l=(2:ℤ)^m+1 := by
  simp_rw [adjacentProductSum_eq]
  exact SunAdjacent.sun_conjecture_4_8_i n hn

theorem adjacency_spectrum (n:ℕ)(hn:6≤n)(s:ℤ):
    (∃ l:List ℕ,l.Perm (List.range' 1 n)∧adjacentProductSum l=s) ↔ minimumScore n≤s ∧ s≤maximumScore n := by
  simp_rw [adjacentProductSum_eq]
  exact SunAdjacent.adjacency_spectrum n hn s

theorem sun_conjecture_4_8_ii_at_most_one (n:ℕ)(hn:2≤n)(i j:ℕ)
    (hi:∃ l:List ℕ,l.Perm (List.range' 1 n)∧l.getLast?=some n∧adjacentProductSum l=(2:ℤ)^i)
    (hj:∃ l:List ℕ,l.Perm (List.range' 1 n)∧l.getLast?=some n∧adjacentProductSum l=(2:ℤ)^j):i=j := by
  simp_rw [adjacentProductSum_eq] at hi hj
  exact SunAdjacent.endpoint_power_unique n hn i j hi hj

#print axioms sun_conjecture_4_8_i
#print axioms adjacency_spectrum
#print axioms sun_conjecture_4_8_ii_at_most_one
end SunAdjacentClaim
