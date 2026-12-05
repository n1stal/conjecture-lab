module
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace ErdosSimonovits1976
open Finset Set Function Filter SimpleGraph
open scoped BigOperators Classical Topology

/-- The actual native complete bipartite forbidden graph. -/
abbrev KB (a b : ℕ) : SimpleGraph (Fin a ⊕ Fin b) :=
  completeBipartiteGraph (Fin a) (Fin b)

/-- A genuine simple bipartite graph whose edge set is given by a set of
ordered left-right pairs. The orientation of the pair is not a graph edge
orientation: adjacency is symmetric. -/
def crossGraph {m q : ℕ} (E : Finset (Fin m × Fin q)) :
    SimpleGraph (Fin m ⊕ Fin q) where
  Adj
    | Sum.inl i, Sum.inr j => (i,j) ∈ E
    | Sum.inr j, Sum.inl i => (i,j) ∈ E
    | _, _ => False
  symm.symm := by intro u v h; cases u <;> cases v <;> exact h
  loopless.irrefl := by intro u; cases u <;> exact id

instance crossGraphDecidable {m q : ℕ} (E : Finset (Fin m × Fin q)) :
    DecidableRel (crossGraph E).Adj := fun u v => by
  cases u <;> cases v <;> exact Classical.propDecidable _

@[simp] theorem crossGraph_adj_inl_inr {m q : ℕ}
    (E : Finset (Fin m × Fin q)) (i : Fin m) (j : Fin q) :
    (crossGraph E).Adj (Sum.inl i) (Sum.inr j) ↔ (i,j) ∈ E := Iff.rfl

@[simp] theorem crossGraph_adj_inr_inl {m q : ℕ}
    (E : Finset (Fin m × Fin q)) (i : Fin m) (j : Fin q) :
    (crossGraph E).Adj (Sum.inr j) (Sum.inl i) ↔ (i,j) ∈ E := Iff.rfl

@[simp] theorem crossGraph_not_adj_inl {m q : ℕ}
    (E : Finset (Fin m × Fin q)) (i j : Fin m) :
    ¬ (crossGraph E).Adj (Sum.inl i) (Sum.inl j) := id

@[simp] theorem crossGraph_not_adj_inr {m q : ℕ}
    (E : Finset (Fin m × Fin q)) (i j : Fin q) :
    ¬ (crossGraph E).Adj (Sum.inr i) (Sum.inr j) := id

theorem crossGraph_le {m q : ℕ} {E F : Finset (Fin m × Fin q)}
    (h : E ⊆ F) : crossGraph E ≤ crossGraph F := by
  intro u v huv
  cases u <;> cases v
  · exact huv
  · exact h huv
  · exact h huv
  · exact huv

theorem crossGraph_le_KB {m q : ℕ} (E : Finset (Fin m × Fin q)) :
    crossGraph E ≤ KB m q := by
  intro u v huv
  cases u <;> cases v <;> simp_all [KB, completeBipartiteGraph, crossGraph]

theorem crossGraph_univ (m q : ℕ) :
    crossGraph (Finset.univ : Finset (Fin m × Fin q)) = KB m q := by
  ext u v
  cases u <;> cases v <;> simp [KB, completeBipartiteGraph, crossGraph]

theorem crossGraph_bipartite {m q : ℕ} (E : Finset (Fin m × Fin q)) :
    (crossGraph E).IsBipartite :=
  SimpleGraph.Colorable.mono_left (crossGraph_le_KB E)
    (SimpleGraph.IsBipartite.completeBipartiteGraph _ _)

/-- The canonical embedding of a left-right pair into the native unordered
edge type. -/
def crossEdgeEmb (m q : ℕ) : (Fin m × Fin q) ↪ Sym2 (Fin m ⊕ Fin q) where
  toFun ij := s(Sum.inl ij.1, Sum.inr ij.2)
  inj' := by
    intro a b h
    change s(Sum.inl a.1, Sum.inr a.2) = s(Sum.inl b.1, Sum.inr b.2) at h
    rcases Sym2.eq_iff.mp h with h | h
    · exact Prod.ext (Sum.inl.inj h.1) (Sum.inr.inj h.2)
    · cases h.1

theorem crossGraph_edgeFinset {m q : ℕ} (E : Finset (Fin m × Fin q)) :
    (crossGraph E).edgeFinset = E.map (crossEdgeEmb m q) := by
  classical
  apply Finset.ext
  intro e
  constructor
  · refine Sym2.inductionOn e ?_
    intro u v he
    have ha : (crossGraph E).Adj u v :=
      (SimpleGraph.mem_edgeSet (crossGraph E)).mp (SimpleGraph.mem_edgeFinset.mp he)
    cases u with
    | inl i =>
      cases v with
      | inl j => exact (crossGraph_not_adj_inl E i j ha).elim
      | inr j => exact Finset.mem_map.mpr ⟨(i,j), ha, rfl⟩
    | inr j =>
      cases v with
      | inl i =>
        refine Finset.mem_map.mpr ⟨(i,j), ha, ?_⟩
        exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)
      | inr i => exact (crossGraph_not_adj_inr E j i ha).elim
  · intro he
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_map.mp he
    exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (crossGraph E)).mpr hij)

theorem crossGraph_edge_card {m q : ℕ} (E : Finset (Fin m × Fin q)) :
    (crossGraph E).edgeFinset.card = E.card := by
  rw [crossGraph_edgeFinset, Finset.card_map]

theorem KB_edge_card (m q : ℕ) : (KB m q).edgeFinset.card = m*q := by
  have h := SimpleGraph.encard_edgeSet_completeBipartiteGraph
    (W₁ := Fin m) (W₂ := Fin q)
  rw [← Set.coe_fintypeCard,SimpleGraph.card_edgeSet] at h
  simp only [ENat.card_eq_coe_fintype_card,Fintype.card_fin] at h
  exact_mod_cast h

/-- No isolated vertices, stated directly in the actual adjacency relation. -/
def NoIsolated {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v, ∃ w, G.Adj v w

theorem KB_noIsolated {m q : ℕ} (hm : 0<m) (hq : 0<q) :
    NoIsolated (KB m q) := by
  intro v
  cases v with
  | inl i => exact ⟨Sum.inr ⟨0,hq⟩, by simp [KB,completeBipartiteGraph]⟩
  | inr j => exact ⟨Sum.inl ⟨0,hm⟩, by simp [KB,completeBipartiteGraph]⟩

end ErdosSimonovits1976
