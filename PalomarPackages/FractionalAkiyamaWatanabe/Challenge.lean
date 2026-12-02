module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
@[expose] public section
namespace FractionalForest

abbrev RPoint := ℝ × ℝ

def OnSegment (a b z : RPoint) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z.1 = (1-t)*a.1+t*b.1 ∧
    z.2 = (1-t)*a.2+t*b.2

def StraightLinePlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ p : V → RPoint, Function.Injective p ∧
    (∀ a b c, G.Adj a b → OnSegment (p a) (p b) (p c) → c = a ∨ c = b) ∧
    (∀ a b c d, G.Adj a b → G.Adj c d →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨
      ∀ z, OnSegment (p a) (p b) z → OnSegment (p c) (p d) z →
        ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ z = p v)

open Finset BigOperators SimpleGraph MeasureTheory Set
noncomputable section

def MeasurableArborization {V:Type*} (G:SimpleGraph V) (k:ℝ)
    (φ:V→Set ℝ) : Prop :=
  0<k ∧ (∀v, NullMeasurableSet (φ v) volume ∧ volume (φ v)=1 ∧ φ v ⊆ Ioo 0 k) ∧
  ∀ α:ℝ, (G.induce {v | α∈φ v}).IsAcyclic

def sourceFractionalVertexArboricity {V:Type*} (G:SimpleGraph V) : ℝ :=
  sInf {k | ∃ φ:V→Set ℝ, MeasurableArborization G k φ}

theorem fractional_akiyama_watanabe_false :
    ∃ G : SimpleGraph (Fin 12), StraightLinePlanar G ∧
      (∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a) ∧
      (8/5:ℝ) < sourceFractionalVertexArboricity G := by
  sorry


theorem fractional_akiyama_watanabe_exact :
    ∃ G : SimpleGraph (Fin 12), StraightLinePlanar G ∧
      (∃ c : Fin 12 → Bool, ∀ a b, G.Adj a b → c a ≠ c b) ∧
      sourceFractionalVertexArboricity G = (37/23:ℝ) := by
  sorry

theorem triangle_free_planar_no_uniform_gap (ε:ℝ)(hε:0<ε) :
    ∃ V : Type, Finite V ∧ ∃ G : SimpleGraph V, StraightLinePlanar G ∧
      (∀ a b c, G.Adj a b → G.Adj b c → ¬G.Adj c a) ∧
      2-ε<sourceFractionalVertexArboricity G := by
  sorry

def bipartitePlanarArboricityValues : Set ℝ :=
  {x | ∃ V : Type, Finite V ∧ ∃ G : SimpleGraph V, StraightLinePlanar G ∧
     (∃ c : V→Bool, ∀ a b, G.Adj a b→c a≠c b) ∧
     x=sourceFractionalVertexArboricity G}

theorem bipartite_planar_arboricity_supremum_two :
    sSup bipartitePlanarArboricityValues=2 := by
  sorry

end
end FractionalForest
