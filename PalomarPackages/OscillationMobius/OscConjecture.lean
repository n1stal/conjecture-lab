module
public import OscPath
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace Oscillation

/-- The oscillation beginning with a descent, with 0-based rank values. -/
def W (n:ℕ) : Perm := piece n 0

noncomputable def M (n:ℕ) : ℕ := (mu (W n)).natAbs

/-- Denominators exactly as printed in Conjecture 21. -/
noncomputable def Eprint (n:ℕ) : ℝ := (M n:ℝ)/(n:ℝ)^2

noncomputable def Oprint (n:ℕ) : ℝ := (M n:ℝ)/((n:ℝ)^2+n)

def InBand (x a b:ℝ) : Prop := a≤x ∧ x≤b

def Conjecture21 : Prop :=
  ∃ a b c d e f g : ℝ,
    0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<g ∧ g<1 ∧
    ∀ n:ℕ, 1≤n →
      InBand (Eprint (12*n+10)) a b ∧ InBand (Oprint (12*n+11)) a b ∧
      InBand (Eprint (12*n+2)) c d ∧ InBand (Oprint (12*n+3)) c d ∧
      InBand (Eprint (12*n+6)) c d ∧ InBand (Oprint (12*n+7)) c d ∧
      InBand (Eprint (12*n+4)) e f ∧ InBand (Oprint (12*n+5)) e f ∧
      InBand (Eprint (12*n+8)) g 1 ∧ InBand (Oprint (12*n+9)) g 1 ∧
      InBand (Eprint (12*n)) g 1 ∧ InBand (Oprint (12*n+1)) g 1

end Oscillation
