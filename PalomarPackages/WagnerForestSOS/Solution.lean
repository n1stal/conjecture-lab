module
public import WitnessFinal
public import WagnerCycleConnectQuick
public import WagnerSourceSets
public import WagnerMobius

@[expose] public section
namespace Wagner
open Finset MvPolynomial

theorem wagner_2012_conjecture13_false :
    ¬∃ c : Finset (Fin 12)→Finset (Fin 12)→ℤ,
      (∀ S C,c S C=1∨c S C= -1) ∧
      (pderiv we (fullForestPoly witnessActualCycle)*
        pderiv wf (fullForestPoly witnessActualCycle) -
        fullForestPoly witnessActualCycle *
          pderiv we (pderiv wf (fullForestPoly witnessActualCycle))) =
        literalSOS witnessActualCycle we wf c := by
  rintro ⟨c,hc,h⟩
  rw [←rayleigh_source witnessActualCycle (show we≠wf by decide),
    ←sos_source witnessActualCycle we wf c] at h
  have hcycle : witnessActualCycle=witnessCycle := by
    funext C
    exact propext (witness_cycles_exact C).symm
  have hh : rayleigh witnessCycle we wf = sosPoly witnessCycle we wf c := by
    -- The decidability instances are proof-irrelevant.
    convert h using 1
    · congr; exact hcycle.symm
    · congr; exact hcycle.symm
  exact mobius_no_signs c hc hh

#print axioms wagner_2012_conjecture13_false
end Wagner
