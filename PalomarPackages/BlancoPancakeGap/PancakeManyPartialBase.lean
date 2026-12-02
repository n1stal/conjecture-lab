module

public import SignedOrbitFinalQ2
public import SignedCheck2Q2
public import SignedCheck3Q2
public import SignedCheck3Q3
public import SignedFast4Q2
public import SignedFast4Q3
public import SignedFast4Q4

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

theorem canonical_partial_psd (n q:ℕ) (hn:n≤5) (hq:2≤q) (hqn:q≤n) (hcond:n≤4∨q=2):
    (sectorMatrix (canonCharge (n:=n) q)-1).PosSemidef := by
  have hn' : n=2∨n=3∨n=4∨n=5 := by omega
  rcases hn' with rfl|rfl|rfl|rfl
  · have h : q=2 := by omega
    subst q
    exact signedPSD2Q2
  · have h : q=2∨q=3 := by omega
    rcases h with rfl|rfl
    · exact signedPSD3Q2
    · exact signedPSD3Q3
  · have h : q=2∨q=3∨q=4 := by omega
    rcases h with rfl|rfl|rfl
    · exact signedFastPSD4Q2
    · exact signedFastPSD4Q3
    · exact signedFastPSD4Q4
  · have h:q=2 := by omega
    subst q
    exact signedOrbitPSD5Q2

theorem many_gap_partial_base (n:ℕ) (hn:n≤5) (r:Fin n→ZMod 2)
    (hr:2≤(chargedSet r).card) (hcond:n≤4∨(chargedSet r).card=2) (u:Perm n→ℂ) : posNorm u≤posEnergy r u := by
  obtain ⟨e,he⟩ := canon_relabel r
  have hqn:(chargedSet r).card≤n := by simpa using card_le_univ (chargedSet r)
  have hp := canonical_partial_psd n (chargedSet r).card hn hr hqn hcond
  have hc : (fun i=>r (e i)) = canonCharge (chargedSet r).card := funext he
  rw [←hc] at hp
  have hs := hp.submatrix (relabelPerm e)
  rw [shifted_relabel] at hs
  exact posNorm_le_of_shift_psd r hs u
#print axioms many_gap_partial_base
end Pancake
