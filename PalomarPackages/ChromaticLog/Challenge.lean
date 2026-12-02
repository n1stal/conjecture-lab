module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
@[expose] public section
namespace ChromaticLog

def ProperColor {V : Type*} (G : SimpleGraph V) (q : ℕ) :=
  {c : V → Fin q // ∀ u v, G.Adj u v → c u ≠ c v}

def IsChromatic {V : Type*} [_hV : Fintype V] (G : SimpleGraph V) (P : Polynomial ℝ) : Prop :=
  ∀ q : ℕ, P.eval (q:ℝ) = (Nat.card (ProperColor G q):ℝ)

theorem dong_conjecture_2_false :
    ∃ (G : SimpleGraph (Bool ⊕ (Fin 3 × Fin 31))) (P : Polynomial ℝ) (x : ℝ),
      G.Connected ∧ IsChromatic G P ∧ x<0 ∧
      0 < (-1:ℝ)^(Fintype.card (Bool ⊕ (Fin 3 × Fin 31)))*P.eval x ∧
      0 < iteratedDeriv 2 (fun t=>Real.log ((-1:ℝ)^(Fintype.card (Bool ⊕ (Fin 3 × Fin 31)))*P.eval t)) x := by sorry

theorem dong_conjecture_3_false :
    ∃ (G : SimpleGraph (Bool ⊕ (Fin 3 × Fin 31))) (P K : Polynomial ℝ) (x : ℝ),
      G.Connected ∧ G≠⊤ ∧ G≠⊥ ∧ IsChromatic G P ∧ IsChromatic (⊤:SimpleGraph (Bool ⊕ (Fin 3 × Fin 31))) K ∧
      x<0 ∧
      0 < (-1:ℝ)^(Fintype.card (Bool ⊕ (Fin 3 × Fin 31)))*P.eval x ∧
      0 < (-1:ℝ)^(Fintype.card (Bool ⊕ (Fin 3 × Fin 31)))*K.eval x ∧
      iteratedDeriv 2 (fun t=>Real.log ((-1:ℝ)^(Fintype.card (Bool ⊕ (Fin 3 × Fin 31)))*K.eval t)) x <
      iteratedDeriv 2 (fun t=>Real.log ((-1:ℝ)^(Fintype.card (Bool ⊕ (Fin 3 × Fin 31)))*P.eval t)) x := by sorry

end ChromaticLog
