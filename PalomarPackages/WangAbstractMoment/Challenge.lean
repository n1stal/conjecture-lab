module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace WangMomentSharp
open Set Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {I:Type*} [hFI : Fintype I] [hDI : DecidableEq I]

def momentSquareSum (x:I→ℝ):ℝ:=∑i,x i^2

def MomentSourceFeasible (n N:ℕ)(a b:Fin N)(x:Fin N→ℝ):Prop :=
  (∀ i,x b≤x i) ∧ (∀ i,x i≤x a) ∧
  (∀ j<n,∑ i,(x i)^(2*j+1)=0) ∧ momentSquareSum x≤(N:ℝ)*x a

def momentValues (n:ℕ):Set ℝ :=
  {r | ∃ (N:ℕ) (a b:Fin N) (x:Fin N→ℝ),MomentSourceFeasible n N a b x ∧ r=(x a+x b)/(N:ℝ)}

def momentGamma (n:ℕ):ℝ := sSup (momentValues n)

open Filter Topology

/-- Wang's sharp abstract odd-moment asymptotic, with odd g=2n+1. -/
theorem wang_abstract_sharp_limit :
  Tendsto (fun n:ℕ => momentGamma n * (2*(n:ℝ)+1)^3 /
    (Real.log (2*(n:ℝ)+1))^2) atTop (𝓝 1) := by
  sorry

end
end WangMomentSharp
