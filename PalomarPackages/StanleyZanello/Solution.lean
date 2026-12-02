module

public import SZPolynomial

@[expose] public section

namespace SZ
open Polynomial
open scoped BigOperators

theorem conjecture_1_1_iv (k:ℕ) (hk:5≤k) :
    ∃ m0:ℕ, k+2≤m0 ∧ ∀ m b:ℕ,m0≤m → k-2≤b →
      ((k:ℤ)-2)*(b:ℤ)≤(k:ℤ)*(m:ℤ)-4*(k:ℤ)+4 →
      Even ((k:ℤ)*((m:ℤ)-(b:ℤ))) →
      (NonnegativeUnimodal (sourcePolynomial k m b) ↔
        ((k:ℤ)-2)*(b:ℤ)≠(k:ℤ)*(m:ℤ)-4*(k:ℤ)+2) :=
  stanley_zanello_conjecture k hk
#print axioms conjecture_1_1_iv
end SZ
