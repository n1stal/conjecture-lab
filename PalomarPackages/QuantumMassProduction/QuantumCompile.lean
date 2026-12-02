module
public import QuantumPrimitive
@[expose] public section
namespace QuantumPrimitive
noncomputable section
open QuantumGate

def compileGate : RevBitGates.Gate W → List (Gate W)
  | .x i => [.one i xMatrix]
  | .cx c t => [.cx c t]
  | .ccx a b t => ccx a b t

theorem compileGate_cost (g : RevBitGates.Gate W) :
    QuantumGate.cost (compileGate g) ≤ g.cost := by
  cases g with
  | x i => simp [compileGate,QuantumGate.cost,Gate.cost,RevBitGates.Gate.cost]
  | cx c t => simp [compileGate,QuantumGate.cost,Gate.cost,RevBitGates.Gate.cost]
  | ccx a b t => rw [compileGate,ccx_cost]; simp [RevBitGates.Gate.cost]

theorem compileGate_valid (g : RevBitGates.Gate W) (hg : g.good) :
    ∀ q ∈ compileGate g, q.valid := by
  cases g with
  | x i =>
    intro q hq; simp [compileGate] at hq; subst q; exact x_valid i
  | cx c t =>
    intro q hq; simp [compileGate] at hq; subst q; exact hg
  | ccx a b t =>
    exact ccx_valid a b t hg.1 hg.2.1 hg.2.2

theorem compileGate_eval [DecidableEq W] (g : RevBitGates.Gate W) (hg : g.good)
    (p : State W) (x : W → Bool) :
    eval (compileGate g) p x = p (g.eval x) := by
  cases g with
  | x i => exact x_eval i p x
  | cx c t => rfl
  | ccx a b t => exact ccx_eval a b t hg.1 hg.2.1 hg.2.2 p x

def compile (gs : List (RevBitGates.Gate W)) : List (Gate W) :=
  gs.flatMap compileGate

theorem compile_cost (gs : List (RevBitGates.Gate W)) :
    QuantumGate.cost (compile gs) ≤ RevBitGates.cost gs := by
  induction gs with
  | nil => simp [compile,QuantumGate.cost]
  | cons g gs ih =>
    simp only [compile,List.flatMap_cons,QuantumGate.cost_append,RevBitGates.cost_cons]
    exact Nat.add_le_add (compileGate_cost g) ih

theorem compile_valid (gs : List (RevBitGates.Gate W)) (hg : ∀ g∈gs,g.good) :
    ∀ q∈compile gs, q.valid := by
  intro q hq
  obtain ⟨g,hg',hq'⟩ := List.mem_flatMap.mp hq
  exact compileGate_valid g (hg g hg') q hq'

theorem compile_eval [DecidableEq W] (gs : List (RevBitGates.Gate W)) (hg : ∀ g∈gs,g.good)
    (p : State W) (x : W → Bool) :
    eval (compile gs) p x = p (RevBitGates.run gs.reverse x) := by
  induction gs generalizing p x with
  | nil => rfl
  | cons g gs ih =>
    simp only [compile,List.flatMap_cons,eval_append]
    change eval (compile gs) (eval (compileGate g) p) x = _
    rw [ih (by intro q hq; exact hg q (by simp [hq]))]
    rw [compileGate_eval g (hg g (by simp))]
    rw [List.reverse_cons,RevBitGates.run_append]
    rfl

end
end QuantumPrimitive
