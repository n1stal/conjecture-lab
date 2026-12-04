module
public import SimplexObstruction
public import MissingPrimes
public import Mathlib.Data.Nat.Prime.Infinite
@[expose] public section
noncomputable section
open FiniteQuantumNoUnit
namespace SimplexQuantum
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-- Main negative theorem with the prior HJS regular-simplex geometry:
no finite family of finite-alphabet independent nonsignalling resources
is exact-universal for finite quantum Bell correlations. One single
fixed finite actual quantum table excludes all finite budgets. -/
theorem no_finite_quantum_unit {L X Y U V:Type}
    [Finite L] [Finite X] [Finite Y] [Fintype U] [Fintype V]
    (S:L→NSBehavior X Y U V) :
    ∃ p:ℕ,p.Prime ∧ FixedObstruction S p := by
  letI : Algebra.FiniteType ℤ (marginalRing S) := finiteType_marginalRing S
  obtain ⟨M,hM⟩ := large_inverse_not_mem (marginalRing S)
  obtain ⟨p,hpM,hp⟩ := Nat.exists_infinite_primes (M+1)
  exact ⟨p,hp,obstruction_from_missing S hp.pos (hM p (by omega) hp)⟩

#print axioms no_finite_quantum_unit
end SimplexQuantum
