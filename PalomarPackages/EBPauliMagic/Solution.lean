module

public import EBMagic.Proven

@[expose] public section
namespace EBMagic
attribute [local irreducible] IsMeasurePrepare IsPauli IsChoiSeparable IsDensity STAB7
/-- The full actual seven-qubit counterexample to the source's Conjecture 4. -/
theorem palomar_main_result :
    ∃ N:Op→Op,IsMeasurePrepare N ∧ IsPauli N ∧ IsChoiSeparable N ∧
      ∃ ρ:Op,IsDensity ρ ∧ IsDensity (N ρ) ∧ N ρ ∉ STAB7 :=
  eb_pauli_counterexample
#print axioms palomar_main_result
end EBMagic
