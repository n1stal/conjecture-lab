module

public import Mathlib.Analysis.Complex.Basic

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import Mathlib.Data.Fin.Tuple.Basic

public import Mathlib.Algebra.BigOperators.Fin

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open scoped BigOperators Topology

open Filter Set

namespace StateFactor

noncomputable section

abbrev Bits (n : ℕ) := Fin n → Bool

abbrev State (n : ℕ) := Bits n → ℂ

abbrev Batch (r n : ℕ) := Fin r × Fin n → Bool
abbrev BatchState (r n : ℕ) := Batch r n → ℂ

def row {r n : ℕ} (x : Batch r n) (j : Fin r) : Bits n := fun i => x (j,i)

def tensor {r n : ℕ} (p : Fin r → State n) : BatchState r n :=
  fun x => ∏ j, p j (row x j)

end

end StateFactor

namespace QuantumGate

noncomputable section

abbrev State (W : Type*) := (W → Bool) → ℂ

inductive Gate (W : Type*)
  | one (i : W) (U : Bool → Bool → ℂ)
  | cx (c t : W)

def Gate.valid {W : Type*} : Gate W → Prop
  | .one _ U => ∀ a b, (∑ c : Bool, star (U c a) * U c b) = if a=b then 1 else 0
  | .cx c t => c ≠ t

def Gate.cost {W : Type*} : Gate W → ℕ
  | .one .. => 0
  | .cx .. => 1

def Gate.eval {W : Type*} [DecidableEq W] (g : Gate W) (s : State W) : State W :=
  match g with
  | .one i U => fun x => ∑ b : Bool, U (x i) b * s (Function.update x i b)
  | .cx c t => fun x => s (Function.update x t (x t ^^ x c))

def eval {W : Type*} [DecidableEq W] : List (Gate W) → State W → State W
  | [], s => s
  | g :: gs, s => eval gs (g.eval s)

def cost {W : Type*} (gs : List (Gate W)) := (gs.map Gate.cost).sum

def embedClean {W A : Type*} (p : State W) : State (W ⊕ A) := by
  classical
  exact fun x => if ∀ a, x (.inr a)=false then p (fun w => x (.inl w)) else 0

def zeroBasis {W : Type*} : State W := by
  classical
  exact fun x => if x = fun _ => false then 1 else 0

def PrepCost {W : Type} (ψ : State W) (c : ℕ) : Prop := by
  classical
  exact ∃ (A : Type) (_ : Finite A), ∃ gs : List (Gate (W ⊕ A)),
      (∀ g ∈ gs, g.valid) ∧ cost gs ≤ c ∧ eval gs (embedClean zeroBasis) = embedClean ψ

def prepCopies (n : ℕ) (ψ : StateFactor.State n) (r c : ℕ) : Prop :=
  PrepCost (StateFactor.tensor (fun _ : Fin r => ψ)) c

def cnotCost (n : ℕ) (ψ : StateFactor.State n) (r : ℕ) : ℕ :=
  sInf {c : ℕ | prepCopies n ψ r c}

end

end QuantumGate

namespace NoAncilla
noncomputable section
open QuantumGate
def BarePrep {W : Type} (ψ : State W) (c : ℕ) : Prop := by
  classical
  exact ∃ gs : List (Gate W), (∀ g∈gs,g.valid) ∧ cost gs≤c ∧ eval gs zeroBasis=ψ

def bareCopies (n : ℕ) (ψ : StateFactor.State n) (r c : ℕ) : Prop :=
  BarePrep (StateFactor.tensor (fun _ : Fin r => ψ)) c

def bareCnotCost (n : ℕ) (ψ : StateFactor.State n) (r : ℕ) : ℕ :=
  sInf {c : ℕ | bareCopies n ψ r c}

theorem no_extra_ancilla_polynomial (n : ℕ) (hn : 0<n)
    (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1) :
    ∃ L : ℝ, 0≤L ∧ L≤284*(n+1:ℝ)^4 ∧
      Tendsto (fun r:ℕ => (cnotCost n ψ r:ℝ)/r) atTop (𝓝 L) ∧
      Tendsto (fun r:ℕ => (bareCnotCost n ψ r:ℝ)/r) atTop (𝓝 L) := by
  sorry
end
end NoAncilla
