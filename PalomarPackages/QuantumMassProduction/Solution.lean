module
public import MassProductionMain
@[expose] public section
open scoped BigOperators Topology
open Filter Set
namespace QuantumGate
noncomputable section

/-- The least CNOT count among actual finite clean-ancilla state preparations.
For normalized states this set is nonempty, by naive_prep. -/
def cnotCost (n : ℕ) (ψ : StateFactor.State n) (r : ℕ) : ℕ :=
  sInf {c : ℕ | prepCopies n ψ r c}

theorem cnotCost_eq_minCost (n : ℕ) (ψ : StateFactor.State n)
    (h : ∑ x, ‖ψ x‖^2=1) (r : ℕ) : cnotCost n ψ r=minCost n ψ h r := by
  apply le_antisymm
  · exact Nat.sInf_le (minCost_spec n ψ h r)
  · apply minCost_le n ψ h r _
    exact @Nat.sInf_mem {c : ℕ | prepCopies n ψ r c} ⟨_,naive_prep n ψ h r⟩

/-- Exact unrestricted-copy quantum mass production in Kretschmer's CNOT
model, the state-preparation question OQP A33. The limit exists; no
approximation, measurement, or non-clean ancillas are used. -/
theorem mass_production_limit (n : ℕ) (ψ : StateFactor.State n)
    (h : ∑ x, ‖ψ x‖^2=1) :
    ∃ L : ℝ, 0≤L ∧ L≤284*(n+1 : ℝ)^4 ∧
      Tendsto (fun r : ℕ => (cnotCost n ψ r : ℝ)/r) atTop (𝓝 L) := by
  obtain ⟨L,hL,hbound,hlim⟩:=minCost_limit_polynomial n ψ h
  refine ⟨L,hL,hbound,?_⟩
  simpa only [cnotCost_eq_minCost n ψ h] using hlim

#print axioms mass_production_limit
end
end QuantumGate
