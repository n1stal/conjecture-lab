module
public import OscConjecture
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
@[expose] public section
namespace Oscillation
open scoped BigOperators
noncomputable def evenMu (r:ℕ) : ℤ := if 3≤r then -mu (piece (2*r-2) 0) else 0
noncomputable def oddMu (r:ℕ) : ℤ := if 2≤r then mu (piece (2*r-1) 0) else 0

/-- Jordan's second totient, in its standard Möbius-divisor-sum form. -/
def jordan2 (r:ℕ) : ℤ :=
  ∑ x∈r.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (x.2:ℤ)^2

def residueCorrection (r c:ℕ) : ℤ :=
  ∑ x∈r.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (if x.2%3=c then 1 else 0)

/-- The half-length normalization consistent with the numerical bands reported in the paper. -/
noncomputable def Ehalf (n:ℕ) : ℝ := (M n:ℝ)/((n/2:ℕ):ℝ)^2
noncomputable def Ohalf (n:ℕ) : ℝ := (M n:ℝ)/(((n/2:ℕ):ℝ)^2+(n/2:ℕ))

def Conjecture21Corrected : Prop :=
  ∃ a b c d e f g : ℝ,
    0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<g ∧ g<1 ∧
    ∀ n:ℕ, 1≤n →
      InBand (Ehalf (12*n+10)) a b ∧ InBand (Ohalf (12*n+11)) a b ∧
      InBand (Ehalf (12*n+2)) c d ∧ InBand (Ohalf (12*n+3)) c d ∧
      InBand (Ehalf (12*n+6)) c d ∧ InBand (Ohalf (12*n+7)) c d ∧
      InBand (Ehalf (12*n+4)) e f ∧ InBand (Ohalf (12*n+5)) e f ∧
      InBand (Ehalf (12*n+8)) g 1 ∧ InBand (Ohalf (12*n+9)) g 1 ∧
      InBand (Ehalf (12*n)) g 1 ∧ InBand (Ohalf (12*n+1)) g 1

end Oscillation
