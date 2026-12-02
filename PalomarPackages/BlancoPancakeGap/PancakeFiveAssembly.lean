module

public import FiveSparseGap
public import FiveAbsGlobal
public import PancakeSignedMix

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
open scoped BigOperators ComplexConjugate
open Finset Complex
noncomputable section
variable {n:ℕ}

def signedManyBound (n:ℕ):Prop:=
  ∀s:Fin n→ZMod 2,2≤(chargedSet s).card→∀u:Perm n→ℂ,posNorm u≤posEnergy s u

def hardSignedBound (n:ℕ):Prop:=
  ∀r:Fin n→ZMod 5,hardCharge r→∀u:Perm n→ℂ,beta5 n*posNorm u≤posEnergy r u

theorem hardSigned_of_abs (n:ℕ) (h:absHardBound n):hardSignedBound n:=by
  intro r hr u
  have hh:=h r hr (fun p=>‖u p‖)
  rw[absPosNorm_sector] at hh
  exact le_trans hh (absPos_lower_sector r u)

theorem five_sector_lower_of_cases (n:ℕ) (hn:2≤n)
    (hS:signedManyBound n) (hHard:hardSignedBound n)
    (r:Fin n→ZMod 5) (hr:r≠0) (u:Perm n→ℂ):
    beta5 n*posNorm u≤posEnergy r u:=by
  by_cases h:hardCharge r
  · exact hHard r h u
  · have hq:0<chargeCount r:=by
      by_contra hh
      exact hr (chargeCount_zero r (by omega))
    have hh:chargeCount r=1∨(chargeCount r=2∧chargeTotal r=0):=by
      unfold hardCharge at h
      by_cases h1:chargeCount r=1
      · exact Or.inl h1
      · have h2:chargeCount r=2:=by by_contra hh;exact h (Or.inl (by omega))
        right
        refine ⟨h2,?_⟩
        by_contra ht
        exact h (Or.inr ⟨h2,ht⟩)
    rcases hh with h1|⟨h2,ht⟩
    · obtain ⟨x,t,ht,he⟩:=chargeCount_single r h1
      rw[he]
      exact five_single_lower hn x t ht u
    · obtain ⟨x,y,t,hxy,ht,he⟩:=chargeCount_opposite r h2 ht
      rw[he]
      rcases root5_nonzero_choices t ht with hp|hm
      · exact five_positive_pair_lower hn x y hxy t hp u
      · have hcard:(chargedSet (doubleCharge x y)).card=2:=by
          have he':chargedSet (doubleCharge x y)=({x,y}:Finset (Fin n)):=by
            ext i
            by_cases hix:i=x
            · subst i;simp[doubleCharge,singleCharge,hxy]
            · by_cases hiy:i=y
              · subst i;simp[doubleCharge,singleCharge,hxy.symm]
              · simp[doubleCharge,singleCharge,hix,hiy]
          rw[he',card_insert_of_notMem (by simpa using hxy),card_singleton]
        have hB:=negative_pair5_lower x y hxy t hm (hS _ (by omega)) u
        have hN:0≤posNorm u:=by rw[posNorm_eq_normSq];exact sum_nonneg fun _ _=>Complex.normSq_nonneg _
        exact le_trans (by simpa using mul_le_mul_of_nonneg_right (beta5_lt_one n hn).le hN) hB

theorem five_full_lower_of_cases (n:ℕ) (hn:2≤n)
    (hS:signedManyBound n) (hHard:hardSignedBound n):
    ∀f:Deck 5 n→ℂ,deckMean f=0→beta5 n*deckNorm f≤deckEnergy f:=by
  intro f hf
  apply deck_bound_of_sector_bound _ _ f hf
  intro r u hu
  by_cases hr:r=0
  · subst r
    have hh:=unsigned_gap_all n u (hu.resolve_left (by simp))
    rw[unsignedEnergy_eq (m:=5)] at hh
    have hN:0≤posNorm u:=by rw[posNorm_eq_normSq];exact sum_nonneg fun _ _=>Complex.normSq_nonneg _
    exact le_trans (by simpa using mul_le_mul_of_nonneg_right (beta5_lt_one n hn).le hN) hh
  · exact five_sector_lower_of_cases n hn hS hHard r hr u

theorem beta5_schreier_witness (n:ℕ) (hn:0<n):
    ∃f:SchreierState 5 n→ℂ,schreierMean f=0∧0<schreierNorm f∧schreierEnergy f=beta5 n*schreierNorm f:=by
  unfold beta5
  rcases le_total (naturalBeta n a5) (naturalBeta n (-b5)) with h|h
  · rw[min_eq_left h]
    obtain ⟨f,hm,hN,hE⟩:=general_schreier_witness n hn (1:ZMod 5) (by decide)
    rw[root5_one_re] at hE
    exact ⟨f,hm,hN,hE⟩
  · rw[min_eq_right h]
    obtain ⟨f,hm,hN,hE⟩:=general_schreier_witness n hn (2:ZMod 5) (by decide)
    rw[root5_two_re] at hE
    exact ⟨f,hm,hN,hE⟩

theorem five_gap_equality_of_cases (n:ℕ) (hn:2≤n) (hS:signedManyBound n) (hHard:hardSignedBound n):
    normalizedFullGap 5 n=beta5 n∧normalizedSchreierGap 5 n=beta5 n:=by
  apply full_schreier_eq_of_lower_witness n (by omega) _
    (five_full_lower_of_cases n hn hS hHard) (beta5_schreier_witness n (by omega))

end
end Pancake
