module
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Image
public import Mathlib.SetTheory.Cardinal.Finite
@[expose] public section
open Finset Set
namespace FSPrefix

abbrev Ground {κ:Type} (a:κ→ℕ) := Σ i:κ,Fin (a i)

def ClassIndep {κ:Type} [Fintype κ] [DecidableEq κ] {a:κ→ℕ}
    (I:Finset (Ground a)) : Prop :=
  I.card<Fintype.card κ ∧ (I.image Sigma.fst).card=I.card

def IsTruncPartition {κ:Type} [Fintype κ] [DecidableEq κ] {a:κ→ℕ}
    (M:Matroid (Ground a)) : Prop :=
  ∀ I:Finset (Ground a),M.Indep I ↔ ClassIndep I

noncomputable def indicator {α:Type} (B:Finset α) : α→ℝ := by
  classical exact fun e=>if e∈B then 1 else 0

def BaseVertices {α:Type} [Fintype α] (M:Matroid α) : Set (α→ℝ) :=
  {v | ∃ B:Finset α,M.IsBase B ∧ v=indicator B}

noncomputable def BasePolytope {α:Type} [Fintype α] (M:Matroid α) : Set (α→ℝ) :=
  convexHull ℝ (BaseVertices M)

/-- Full geometric count of nonempty exposed faces of affine dimension k.
For finite polytopes all geometric faces are exposed. -/
noncomputable def FCount {α:Type} [Fintype α] (M:Matroid α) (k:ℕ) : ℕ :=
  Nat.card { F : Set (α→ℝ) // F.Nonempty ∧ IsExposed ℝ (BasePolytope M) F ∧
    Module.finrank ℝ (affineSpan ℝ F).direction=k }

/-- Pairwise base exchanges witness connectedness of this full-ground matroid. -/
def PairExchange {α:Type} [DecidableEq α] (M:Matroid α) : Prop :=
  ∀ e f:α,e≠f→∃ B:Finset α,e∈B ∧ f∉B ∧ M.IsBase B ∧
    M.IsBase (insert f (B.erase e))

end FSPrefix
