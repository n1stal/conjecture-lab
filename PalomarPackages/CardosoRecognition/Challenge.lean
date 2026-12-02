module
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
namespace Cardoso
noncomputable section
set_option linter.unusedSectionVars false
open scoped BigOperators
open Finset
variable {V : Type*} [fV : Fintype V] [dV : DecidableEq V]

def supported (S : Finset V) (x : V→ℝ) : Prop :=
  ∀ u ∉ S, x u = 0

def adjAction (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (x : V→ℝ) (u : V) : ℝ :=
  ∑ v, if G.Adj u v then x v else 0

def qform (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (x : V→ℝ) : ℝ :=
  ∑ u, x u * adjAction G x u

/-- Least eigenvalue of the adjacency matrix on the induced graph S.
A nonzero supported eigenvector certifies attainment; the Rayleigh
lower bound certifies no smaller eigenvalue. -/
def leastOn (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (S : Finset V) (lam : ℝ) : Prop :=
  (∃ x : V→ℝ, supported S x ∧ x ≠ 0 ∧ ∀ u ∈ S, adjAction G x u = lam * x u) ∧
  ∀ x : V→ℝ, supported S x → lam * ∑ u, (x u)^2 ≤ qform G x

def objective (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (τ : ℝ) (x : V→ℝ) : ℝ :=
  2*(∑ u, x u) - (∑ u, (x u)^2) - qform G x / τ

/-- Attained optimal value of Cardoso's convex QP, zero extending
vectors on S. This works over the real vector space without compactness
claims because the witness and global inequality are explicit. -/
def valueOn (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (S : Finset V) (τ ν : ℝ) : Prop :=
  (∃ x : V→ℝ, supported S x ∧ (∀ u, 0≤x u) ∧ objective G τ x = ν) ∧
  ∀ x : V→ℝ, supported S x → (∀ u, 0≤x u) → objective G τ x ≤ ν

def stableCard (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u∈S, ∀ v∈S, ¬ G.Adj u v

/-- Source convex-QP graph: its independence number equals the attained
quadratic optimum at minus the actual least adjacency eigenvalue. -/
def IsQGraph (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] : Prop :=
  ∃ τ : ℝ, 0<τ ∧ leastOn G univ (-τ) ∧ valueOn G univ τ (G.indepNum : ℝ)

end
namespace MatchingReduction
noncomputable section
open Finset
universe u v
variable {E : Type u} {P : Type v} [fE : Fintype E] [dE : DecidableEq E] [fP : Fintype P] [dP : DecidableEq P]
set_option linter.unusedSectionVars false

/-- The cubic linear 3-dimensional matching input, with equal labeled
coordinate parts P and tuples indexed by E. Fibers have exactly three
tuples and two distinct coordinates determine a tuple. -/
structure Instance (E : Type u) (P : Type v) [fE : Fintype E] [dE : DecidableEq E] [fP : Fintype P] [dP : DecidableEq P] where
  coord : Fin 3 → E → P
  linear : ∀ a b : Fin 3, a≠b → ∀ u v, coord a u=coord a v → coord b u=coord b v → u=v
  fibers : ∀ a p, (univ.filter fun e => coord a e=p).card=3
  nonempty : 0 < Fintype.card P

namespace Instance
variable (I : Instance E P)

def conflict : SimpleGraph E where
  Adj u v := u≠v ∧ ∃ a : Fin 3, I.coord a u=I.coord a v
  symm := ⟨by
    intro u v h
    obtain ⟨huv,a,ha⟩ := h
    exact ⟨Ne.symm huv,a,ha.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel I.conflict.Adj := fun _u _v => inferInstanceAs (Decidable (_ ∧ _))

def IsMatching (S : Finset E) : Prop :=
  ∀ u∈S,∀ v∈S,u≠v→∀ a:Fin 3,I.coord a u≠I.coord a v

def PerfectMatching : Prop :=
  ∃ S : Finset E, I.IsMatching S ∧ S.card=Fintype.card P

theorem reduction_parameters :
    Fintype.card E=3*Fintype.card P ∧
    (∀ u:E, (univ.filter (I.conflict.Adj u)).card=6) ∧
    leastOn I.conflict univ (-3) ∧
    valueOn I.conflict univ 3 (Fintype.card P) ∧
    (IsQGraph I.conflict ↔ I.PerfectMatching) := by
  sorry

end Instance
end
end MatchingReduction
end Cardoso
