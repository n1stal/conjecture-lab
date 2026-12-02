module
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Guiduli
noncomputable section
open Finset
universe u
variable {V : Type u} [fV : Fintype V] [dV : DecidableEq V]
variable (G : SimpleGraph V) [aG : DecidableRel G.Adj]
set_option linter.unusedSectionVars false

def adjAction (x : V → ℝ) (v : V) : ℝ :=
  ∑ w, if G.Adj v w then x w else 0

def qform (x : V → ℝ) : ℝ := ∑ v, x v * adjAction G x v

def Largest (r : ℝ) : Prop :=
  (∃ x : V → ℝ, x ≠ 0 ∧ ∀ v, adjAction G x v = r * x v) ∧
    ∀ x : V → ℝ, qform G x ≤ r * ∑ v, (x v)^2

def TwoColorable (G : SimpleGraph V) : Prop :=
  ∃ c : V → Fin 2, ∀ v w, G.Adj v w → c v ≠ c w

abbrev Vertex (q:ℕ) := ZMod 5 × Fin q

def family (q:ℕ) : SimpleGraph (Vertex q) where
  Adj u v := v.1=u.1+1 ∨ v.1=u.1-1
  symm := ⟨by
    intro u v h
    rcases h with h|h
    · exact Or.inr (by rw [h]; ring)
    · exact Or.inl (by rw [h]; ring)⟩
  loopless := ⟨by
    intro u h
    rcases h with h|h
    · have hh := congrArg (fun x:ZMod 5=>x-u.1) h
      simp at hh
      exact (by decide : (0:ZMod 5)≠1) hh
    · have hh := congrArg (fun x:ZMod 5=>x-u.1) h
      have bad : (0:ZMod 5) = -1 := by
        calc
          _ = u.1-u.1 := by ring
          _ = (u.1-1)-u.1 := hh
          _ = _ := by ring
      exact (by decide : (0:ZMod 5) ≠ -1) bad⟩

instance familyDec (q:ℕ) : DecidableRel (family q).Adj :=
  fun u v => inferInstanceAs (Decidable (v.1=u.1+1 ∨ v.1=u.1-1))

theorem dense_family (q:ℕ) (hq:0<q) (hodd:Odd q) :
    (family q).Connected ∧
    (family q).edgeFinset.card=5*q*q ∧
    0<(family q).edgeFinset.card ∧
    5*(family q).edgeFinset.card=(Fintype.card (Vertex q))^2 ∧
    4*(family q).edgeFinset.card≤(Fintype.card (Vertex q))^2 ∧
    Largest (family q) (2*(q:ℝ)) ∧
    ∀ (H:SimpleGraph (Vertex q)) [_aH:DecidableRel H.Adj],
      H.edgeFinset.card=(family q).edgeFinset.card →
      ∀ r:ℝ, Largest H r →
        2*(q:ℝ)≤r ∧ (TwoColorable H → 2*(q:ℝ)<r) := by sorry

theorem unbounded_counterexamples (N:ℕ) :
    ∃ q:ℕ, N≤Fintype.card (Vertex q) ∧
      (family q).Connected ∧
      0<(family q).edgeFinset.card ∧
      5*(family q).edgeFinset.card=(Fintype.card (Vertex q))^2 ∧
      (family q).edgeFinset.card≤(Fintype.card (Vertex q))^2/4 ∧
      ∃ r:ℝ, Largest (family q) r ∧
        ∀ (H:SimpleGraph (Vertex q)) [_aH:DecidableRel H.Adj],
          H.edgeFinset.card=(family q).edgeFinset.card →
          ∀ s:ℝ, Largest H s → r≤s ∧ (TwoColorable H → r<s) := by sorry

end
end Guiduli
