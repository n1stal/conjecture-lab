module

public import PancakeManyPartialBase
public import SignedOrbitFinal
public import PancakeFourChargeStep

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators Matrix ComplexOrder
open Finset Complex Matrix

theorem many_gap_base (n:ℕ) (hn:n≤5) (r:Fin n→ZMod 2)
    (hr:2≤(chargedSet r).card) (u:Perm n→ℂ) : posNorm u≤posEnergy r u := by
  by_cases hcond:n≤4∨(chargedSet r).card=2
  · exact many_gap_partial_base n hn r hr hcond u
  · have hn5:n=5 := by omega
    subst n
    by_cases h3:(chargedSet r).card=3
    · obtain ⟨e,he⟩ := canon_relabel r
      have hc : (fun i=>r (e i)) = canonCharge 3 := by
        funext i
        rw [←h3]
        exact he i
      have hp := signedOrbitPSD5Q3
      rw [←hc] at hp
      have hs := hp.submatrix (relabelPerm e)
      rw [shifted_relabel] at hs
      exact posNorm_le_of_shift_psd r hs u
    · have hr4:4≤(chargedSet r).card := by omega
      exact four_charge_gap_step (n:=4) (by decide) r hr4 u (fun s hs v =>
        many_gap_partial_base 4 (by decide) s hs (Or.inl (by decide)) v)
#print axioms many_gap_base
end Pancake
