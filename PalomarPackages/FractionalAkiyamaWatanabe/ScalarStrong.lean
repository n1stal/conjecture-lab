module
public import Mathlib.Data.Nat.Basic
public section
namespace FractionalForest

/-- Aggregate group counts in the doubled tree underlying the base quadrangulation. -/
theorem base_scalar_strong (a b c d l e f:ℕ)
    (ha:a≤2)(hb:b≤2)(hc:c≤2)(hd:d≤2)(hl:l≤2)(he:e≤1)(hf:f≤1)
    (ha':a=2→b+l≤1)(hb':b=2→a+c≤1)(hc':c=2→b+d+f≤1)
    (hd':d=2→c+e≤1)(hl':l=2→a≤1) :
    4*(a+b)+5*c+2*(d+l+f)+e≤23 := by
  by_cases hA:a=2 <;> by_cases hB:b=2 <;> by_cases hC:c=2 <;>
    by_cases hD:d=2 <;> by_cases hL:l=2 <;> omega
end FractionalForest
