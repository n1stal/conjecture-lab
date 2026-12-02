module
public import PancakePrefix
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
@[expose] public section
namespace Pancake
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {m n : ℕ} [modelNZ : NeZero m]

def SchreierState (m n : ℕ) := Fin n × ZMod m

def schreierFlip (k : Fin n) (e : ZMod m) (s : SchreierState m n) : SchreierState m n :=
  (reverseAt k s.1, s.2 + if s.1.val ≤ k.val then e else 0)

def deckInner (f g : Deck m n → ℂ) : ℂ :=
  ∑ p : Equiv.Perm (Fin n), ∑ c : Fin n → ZMod m, conj (f ⟨p,c⟩) * g ⟨p,c⟩

def deckNorm (f : Deck m n → ℂ) : ℝ := (deckInner f f).re

def deckMean (f : Deck m n → ℂ) : ℂ :=
  ∑ p : Equiv.Perm (Fin n), ∑ c : Fin n → ZMod m, f ⟨p,c⟩

def schreierNorm (f:SchreierState m n→ℂ) : ℝ :=
  ∑ s:Fin n×ZMod m,Complex.normSq (f s)

def schreierMean (f:SchreierState m n→ℂ) : ℂ :=
  ∑ s:Fin n×ZMod m,f s

def sourceColors (m:ℕ):Finset (ZMod m):={1,-1}

def sourceFullLap (f:Deck m n→ℂ) (g:Deck m n):ℂ:=
  ∑k:Fin n,∑e∈sourceColors m,(f g-f (g.flip k e))

def sourceSchreierLap (f:SchreierState m n→ℂ) (g:SchreierState m n):ℂ:=
  ∑k:Fin n,∑e∈sourceColors m,(f g-f (schreierFlip k e g))

def sourceDeckEnergy (f:Deck m n→ℂ):ℝ:=(deckInner f (sourceFullLap f)).re

def sourceSchEnergy (f:SchreierState m n→ℂ):ℝ:=
  (∑s:Fin n×ZMod m,conj (f s)*sourceSchreierLap f s).re

def sourceFullRayleigh (m n:ℕ) [modelNZ : NeZero m]:Set ℝ:=
  {t | ∃ f:Deck m n→ℂ,deckMean f=0∧0<deckNorm f∧sourceDeckEnergy f/deckNorm f=t}

def sourceSchRayleigh (m n:ℕ) [modelNZ : NeZero m]:Set ℝ:=
  {t | ∃ f:SchreierState m n→ℂ,schreierMean f=0∧0<schreierNorm f∧sourceSchEnergy f/schreierNorm f=t}

/-- Blanco, arXiv:2608.15398v2, Conjecture 5.1, in the actual unnormalized generator convention. -/
theorem blanco_conjecture_5_1 (m n:ℕ) [modelNZ : NeZero m] (hm:2≤m) (hn:2≤n) :
    sInf (sourceFullRayleigh m n)=sInf (sourceSchRayleigh m n) ↔
      (m≤5∨(m=6∧7≤n)) := by
  sorry

end
end Pancake
