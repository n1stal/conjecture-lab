module

/-
# Cazenave Conjecture 6(iv), rank inequality
Source: arXiv:2611.03879v1, Section 7, Conjecture 6(iv), second inequality.
-/
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

namespace CazenaveRank
open Finset SimpleGraph Matrix
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ordinary real adjacency matrix, zero on the diagonal. -/
def adjacency : Matrix V V ℝ := fun v u => if G.Adj v u then 1 else 0

noncomputable def root (v : V) : ℝ := Real.sqrt (G.degree v : ℝ)
noncomputable def weight (v u : V) : ℝ := 1/(root G v * root G u)

/-- Symmetric weight of an unordered edge. -/
noncomputable def edgeWeight : Sym2 V→ℝ :=
  Sym2.lift ⟨weight G,fun a b=>by unfold weight; rw [mul_comm]⟩

/-- The second inequality of Conjecture 6(iv), for every permitted graph. -/
theorem cazenave_conjecture_6_iv_rank (hconn : G.Connected) (hn : 2≤Fintype.card V) :
    (3/2:ℝ)*Real.sqrt ((adjacency G).rank:ℝ)+1-(3/2:ℝ)*Real.sqrt 2≤
    ∑ e∈G.edgeFinset,edgeWeight G e := by
  sorry

end CazenaveRank
