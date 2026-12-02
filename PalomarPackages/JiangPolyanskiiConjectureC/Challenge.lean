module
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
@[expose] public section
namespace JiangPolyanskii
open Matrix
variable {V W:Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [Fintype V] [DecidableEq V] in
lemma adj_hermitian (G:SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix)

noncomputable def graphEig (G:SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V)→ℝ := (adj_hermitian G).eigenvalues₀

def graphRadius (G:SimpleGraph V) [DecidableRel G.Adj] (t:ℝ) : Prop :=
  (∃ j:Fin (Fintype.card V),graphEig G j=t) ∧ ∀ j:Fin (Fintype.card V),graphEig G j≤t

def graphSecond (G:SimpleGraph V) [DecidableRel G.Adj] (t:ℝ) : Prop :=
  ∃ j:Fin (Fintype.card V), j.val=1 ∧ graphEig G j=t

/-- Non-induced containment, exactly as in the source conjecture. -/
def contained (H:SimpleGraph W) (G:SimpleGraph V) : Prop :=
  ∃ f:W↪V,∀ x y:W,H.Adj x y→G.Adj (f x) (f y)

/-- Literal graph eigenvalue multiplicity, counted in the ordered Hermitian list. -/
noncomputable def multiplicity (G:SimpleGraph V) [DecidableRel G.Adj] (t:ℝ):ℕ := by
  classical
  exact (Finset.univ.filter fun j:Fin (Fintype.card V)=>graphEig G j=t).card

noncomputable section

/-- The order is the minimum size of a finite graph of spectral radius t.
If none exists, the infimum is zero in Nat; natural-number division by zero
then gives precisely the source's convention |V|/∞=0. For a positive
spectral radius the feasible orders are positive. -/
def spectralOrder (t:ℝ):ℕ :=
  sInf {n:ℕ | ∃ G:SimpleGraph (Fin n), ∃ d:DecidableRel G.Adj,@graphRadius (Fin n) _ _ G d t}

def ConjectureC : Prop :=
  ∀ t:ℝ,0<t →
  ∃ m:ℕ,∃ sizes:Fin m→ℕ, ∃ H:(i:Fin m)→SimpleGraph (Fin (sizes i)),
  (∀ i,∃ d:DecidableRel (H i).Adj,∃ r:ℝ,
    @graphRadius (Fin (sizes i)) _ _ (H i) d r ∧ t<r) ∧
  ∀ (V:Type) (f:Fintype V) (e:DecidableEq V) (G:SimpleGraph V) (d:DecidableRel G.Adj),
    G.Connected → (∀ i,¬@contained V (Fin (sizes i)) (H i) G) →
    @graphSecond V f e G d t →
    @multiplicity V f e G d t≤@Fintype.card V f/spectralOrder t

theorem jiang_polyanskii_conjecture_C_false : ¬ConjectureC := by sorry
end
end JiangPolyanskii
