module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Real.Sqrt

public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace Oboudi
open Finset Polynomial
variable {V : Type*} [hF : Fintype V] [hE : DecidableEq V] (G : SimpleGraph V) [hA : DecidableRel G.Adj]
def Dom (S : Finset V) : Prop := ∀ v, v∈S ∨ ∃ w∈S, G.Adj v w
instance decidableDom (S : Finset V) : Decidable (Dom G S) := by unfold Dom; infer_instance
def domSets : Finset (Finset V) := Finset.univ.powerset.filter (Dom G)
def d (k : ℕ) : ℕ := ((domSets G).filter (fun S=>S.card=k)).card
noncomputable def D : Polynomial ℤ := ∑ S∈domSets G, X^S.card

theorem gal_question_four (hodd : Odd (Nat.card ((D G).map (Int.castRingHom ℚ)).Gal)) :
    Nat.card ((D G).map (Int.castRingHom ℚ)).Gal = 1 := by
  sorry
end Oboudi
