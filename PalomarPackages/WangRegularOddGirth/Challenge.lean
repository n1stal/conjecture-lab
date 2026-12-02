module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fintype.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
namespace WangRegular
open Matrix Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V:Type*} [hFV : Fintype V] [hDV : DecidableEq V]

def oddGirthAtLeast (G:SimpleGraph V) (g:ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.IsCycle → Odd p.length → g ≤ p.length

lemma adjHermitian (G:SimpleGraph V) [hAdj : DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix

def graphMin (G:SimpleGraph V) [hAdj : DecidableRel G.Adj] : ℝ :=
  ⨅ i:V,(adjHermitian G).eigenvalues i

def regularRatio (G:SimpleGraph V) [hAdj : DecidableRel G.Adj] (d:ℕ) : ℝ :=
  ((d:ℝ)+graphMin G)/(Fintype.card V:ℝ)

/-- Actual source supremum over all finite, nonempty regular simple graphs.
Finite vertex types may be relabelled by Fin n, so this is no restriction. -/
def regularValues (g:ℕ) : Set ℝ := by
  classical
  exact {x | ∃ n:ℕ,0<n ∧ ∃ G:SimpleGraph (Fin n),∃ d:ℕ,
    (∀v,G.degree v=d) ∧ oddGirthAtLeast G g ∧ x=regularRatio G d}

def regularGamma (g:ℕ) : ℝ := sSup (regularValues g)

open Filter
open scoped Topology

theorem wang_regular_sharp_limit :
    Tendsto (fun m:ℕ=>((2*m+1:ℕ):ℝ)^3*regularGamma (2*m+1)) atTop
      (𝓝 (Real.pi^2)) := by sorry

end
end WangRegular
