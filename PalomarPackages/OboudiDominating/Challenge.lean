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

@[expose] public section

namespace Oboudi
open Finset Polynomial
variable {V : Type*} [hF : Fintype V] [hE : DecidableEq V] (G : SimpleGraph V) [hA : DecidableRel G.Adj]
def Dom (S : Finset V) : Prop := ∀ v, v∈S ∨ ∃ w∈S, G.Adj v w
instance decidableDom (S : Finset V) : Decidable (Dom G S) := by unfold Dom; infer_instance
def domSets : Finset (Finset V) := Finset.univ.powerset.filter (Dom G)
def d (k : ℕ) : ℕ := ((domSets G).filter (fun S=>S.card=k)).card
noncomputable def D : Polynomial ℤ := ∑ S∈domSets G, X^S.card

def Isolated (v:V) : Prop := ∀ w:V,¬G.Adj v w
def Attached (B I:Finset V) (b:V) : Finset V :=
 (Finset.univ\(B∪I)).filter (G.Adj b)

def Sunlike : Prop :=
 ∃ B I:Finset V, Disjoint B I ∧
 (∀ i∈I, Isolated G i) ∧
 (∀ l∈(Finset.univ\(B∪I)), ∃ b∈B,G.Adj l b ∧ ∀ w,G.Adj l w→w=b) ∧
 (∀ b∈B,(Attached G B I b).card=1 ∨ (Attached G B I b).card=2)

theorem oboudi_conjecture (hs:((D G).map (Int.castRingHom ℝ)).Splits) : Sunlike G := by
  sorry
end Oboudi
