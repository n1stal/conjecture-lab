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

def nonNeighbors (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (u : V) : Finset V :=
  Finset.univ.filter fun v => ¬ G.Adj u v

def noIsolated (G : SimpleGraph V) : Prop := ∀ u, ∃ v, G.Adj u v

/-- The source's adverse conditions, including both open-neighborhood
deletion equalities, with positive τ=-λmin and integral optimum ν. -/
def adverseAt (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] (τ ν : ℕ) : Prop :=
  0 < τ ∧ noIsolated G ∧
  leastOn G univ (-(τ:ℝ)) ∧ valueOn G univ τ ν ∧
  ∀ u, leastOn G (nonNeighbors G u) (-(τ:ℝ)) ∧ valueOn G (nonNeighbors G u) τ ν

def stableCard (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u∈S, ∀ v∈S, ¬ G.Adj u v

def QAt (G : SimpleGraph V) (ν : ℕ) : Prop :=
  (∃ S : Finset V, stableCard G S ∧ S.card = ν) ∧
  ∀ S : Finset V, stableCard G S → S.card ≤ ν

variable {q : ℕ} [nz : NeZero q]
abbrev Cell (q : ℕ) := ZMod q × ZMod q

def line (a : Fin 3) (u : Cell q) : ZMod q :=
  if a.val=0 then u.1 else if a.val=1 then u.2 else u.1+u.2

def latin (q : ℕ) : SimpleGraph (Cell q) where
  Adj u v := u≠v ∧ (u.1=v.1 ∨ u.2=v.2 ∨ u.1+u.2=v.1+v.2)
  symm := ⟨by
    intro u v h
    exact ⟨Ne.symm h.1, h.2.elim (fun h=>Or.inl h.symm)
      (fun h=>h.elim (fun h=>Or.inr (Or.inl h.symm)) (fun h=>Or.inr (Or.inr h.symm)))⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

instance : DecidableRel (latin q).Adj := fun _u _v => inferInstanceAs (Decidable (_ ∧ _))


/-- Source convex-QP graph: its independence number equals the attained
quadratic optimum at minus the actual least adjacency eigenvalue. -/
def IsQGraph (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] : Prop :=
  ∃ τ : ℝ, 0<τ ∧ leastOn G univ (-τ) ∧ valueOn G univ τ (G.indepNum : ℝ)

/-- Source adverse graph with integer least eigenvalue and QP optimum. -/
def IsAdverse (G : SimpleGraph V) [dAdj : DecidableRel G.Adj] : Prop :=
  ∃ τ ν : ℕ, adverseAt G τ ν

theorem cyclic_parameters (hq : 6≤q) (he : Even q) :
    adverseAt (latin q) 3 q ∧ (latin q).indepNum=q-1 := by
  sorry

theorem cyclic_counterexamples (hq:6≤q) (he:Even q) :
    IsAdverse (latin q) ∧ ¬ IsQGraph (latin q) := by
  sorry

theorem not_conjecture42 : ¬ (∀ (V : Type) [_fV : Fintype V] [_dV : DecidableEq V]
    (G : SimpleGraph V) [_dAdj : DecidableRel G.Adj], IsAdverse G → IsQGraph G) := by
  sorry

end
end Cardoso
