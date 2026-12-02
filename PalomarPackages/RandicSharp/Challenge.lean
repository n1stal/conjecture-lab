module
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace AkbariRandic
open Finset
noncomputable section
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} [fV : Fintype V] [oV : LinearOrder V]
variable (G : SimpleGraph V) [dAdj : DecidableRel G.Adj]

def edges : Finset (V×V) :=
  univ.filter fun e => G.Adj e.1 e.2 ∧ e.1<e.2

def productWeight (e:V×V) : ℝ := (G.degree e.1:ℝ)*(G.degree e.2:ℝ)
def weight (e:V×V) : ℝ := (Real.sqrt (productWeight G e))⁻¹

def randic : ℝ := ∑ e∈edges G,weight G e

def IsMatching (M:Finset (V×V)) : Prop :=
  M⊆edges G ∧ ∀ e∈M,∀ f∈M,e≠f → e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2

def matchings : Finset (Finset (V×V)) := by
  classical
  exact (edges G).powerset.filter (IsMatching G)

def matchingNumber : ℕ := (matchings G).sup Finset.card


theorem nearperfect_bound_all :
    (3/2:ℝ)*(matchingNumber G:ℝ)^(2/3:ℝ)-Real.sqrt ((matchingNumber G:ℝ)/2)≤randic G := by
  sorry

theorem sharp_bound_all :
    (matchingNumber G:ℝ)^(2/3:ℝ)≤randic G := by
  sorry

theorem sharpness_K2 :
    matchingNumber (⊤:SimpleGraph (Fin 2))=1 ∧ randic (⊤:SimpleGraph (Fin 2))=1 := by
  sorry


noncomputable def sharpConst : ℝ := (3:ℝ)*2^(-(1/3:ℝ))

theorem asymptotic_lower_all (ε:ℝ) (hε:0<ε) :
    ∃ K:ℕ, ∀ (V:Type u) [_fV:Fintype V] [_oV:LinearOrder V]
      (G:SimpleGraph V) [_dAdj:DecidableRel G.Adj], K≤matchingNumber G →
        (sharpConst-ε)*(matchingNumber G:ℝ)^(2/3:ℝ)≤randic G := by
  sorry

theorem asymptotic_sharp_limit (ε:ℝ) (hε:0<ε) :
    ∃ K:ℕ,
      (∀ (V:Type) [_fV:Fintype V] [_oV:LinearOrder V] (G:SimpleGraph V)
        [_dAdj:DecidableRel G.Adj], K≤matchingNumber G →
        (sharpConst-ε)*(matchingNumber G:ℝ)^(2/3:ℝ)≤randic G) ∧
      (∀ k:ℕ,K≤k → ∃ n:ℕ, ∃ G:SimpleGraph (Fin n), ∃ dAdj:DecidableRel G.Adj,
        @matchingNumber (Fin n) _ _ G dAdj=k ∧
        @randic (Fin n) _ _ G dAdj≤(sharpConst+ε)*(k:ℝ)^(2/3:ℝ)) := by
  sorry

end
end AkbariRandic
