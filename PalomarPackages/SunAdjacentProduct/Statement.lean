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

end SunAdjacentClaim
