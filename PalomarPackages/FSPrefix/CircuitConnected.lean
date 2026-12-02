module
public import Connected
public import Mathlib.Combinatorics.Matroid.Circuit
@[expose] public section
open Finset
namespace FSPrefix
noncomputable section

/-- Standard circuit characterization of a connected full-ground matroid:
every two distinct elements occur in a common circuit. -/
def CircuitConnected {V:Type} (M:Matroid V):Prop :=
  M.E=Set.univ ∧ ∀ e f:V,e≠f→∃ C:Set V,M.IsCircuit C ∧ e∈C ∧ f∈C

theorem circuitConnected_of_pairExchange {V:Type} [DecidableEq V] (M:Matroid V)
    (hE:M.E=Set.univ) (hP:PairExchange M):CircuitConnected M := by
  refine ⟨hE,?_⟩
  intro e f hef
  obtain ⟨B,he,hf,hB,hX⟩:=hP e f hef
  have hfE:f∈M.E:=by simp [hE]
  have hfB:f∉(B:Set V):=hf
  have hfC:f∈M.closure (B:Set V):=by rw [hB.closure_eq];exact hfE
  refine ⟨M.fundCircuit f (B:Set V),hB.fundCircuit_isCircuit hfE hfB,?_,M.mem_fundCircuit _ _⟩
  apply (hB.indep.mem_fundCircuit_iff hfC hfB).mpr
  rw [←Set.insert_sdiff_singleton_comm (Ne.symm hef),←Finset.coe_erase]
  exact hX.indep

theorem trunc_circuitConnected {κ:Type} [Fintype κ] [DecidableEq κ] {a:κ→ℕ}
    {M:Matroid (Ground a)} (hM:IsTruncPartition M) (ha:∀i,0<a i)
    (hκ:2≤Fintype.card κ):CircuitConnected M :=
  circuitConnected_of_pairExchange M (trunc_ground hM hκ) (trunc_pairExchange hM ha hκ)

#print axioms trunc_circuitConnected
end
end FSPrefix
