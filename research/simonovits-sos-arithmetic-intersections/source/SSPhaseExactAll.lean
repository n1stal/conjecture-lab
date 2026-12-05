module
public import SSPhaseExactOutsideSign
public import SSPhaseOutside

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- For all sufficiently large grounds and every nontrivial k, the
exact parity-adjusted integer sign completely decides whether the
maximum can be realized by ordinary intervals. A zero realizes both
an ordinary interval maximum and a genuinely mixed maximum. -/
theorem phaseExact_all_k_transition :
    ∃ N:ℕ,∀ n≥N,∀ k:ℕ,2≤k→k<n→
      ∀ F:Finset (Finset ℕ),IsExtremalK k n F →
      (phaseExactR (n-1) (k-1)<0→
        (∀ S∈F,HasStep S 1) ∧ F.card=phaseExactI (n-1) (k-1)) ∧
      (0<phaseExactR (n-1) (k-1)→¬∀ S∈F,HasStep S 1) ∧
      (phaseExactR (n-1) (k-1)=0→
        ∃ G H:Finset (Finset ℕ),IsExtremalK k n G ∧ IsExtremalK k n H ∧
          (∀ S∈G,HasStep S 1) ∧ (apDir H 1).Nonempty ∧ (apDir H 2).Nonempty) := by
  classical
  obtain ⟨N1,hN1⟩:=phaseExact_band_maximum
  obtain ⟨N2,hN2⟩:=phaseExact_band_ties
  obtain ⟨N3,hN3⟩:=phase_small_excess
  obtain ⟨N4,hN4⟩:=phase_large_interval
  refine ⟨max 1001 (max (max N1 N2) (max N3 N4)),?_⟩
  intro n hn k hk hkn F hF
  have h0:1001≤n ∧ N1≤n ∧ N2≤n ∧ N3≤n ∧ N4≤n := by omega
  let X:=n-1
  let s:=k-1
  let R:=phaseExactR X s
  have hX:1000≤X := by dsimp [X];omega
  have hs:s≤X := by dsimp [s,X];omega
  have hI : phaseExactI X s≤F.card := by
    have hl:=balanced_interval_lower hk hkn.le hF
    unfold phaseExactI
    have he:X-s=n-k:=by dsimp [X,s];omega
    rwa [he]
  change (R<0→(∀ S∈F,HasStep S 1) ∧ F.card=phaseExactI X s) ∧
    (0<R→¬∀ S∈F,HasStep S 1) ∧
    (R=0→∃ G H:Finset (Finset ℕ),IsExtremalK k n G ∧ IsExtremalK k n H ∧
      (∀ S∈G,HasStep S 1) ∧ (apDir H 1).Nonempty ∧ (apDir H 2).Nonempty)
  by_cases hlo:100*s≤17*X
  · have hR:0<R:=phaseExact_R_low hX hlo
    refine ⟨fun h=>False.elim (by omega),?_,fun h=>False.elim (by omega)⟩
    intro _ hp
    have hu:=phaseExact_pure_one_upper hk (extremal_card_two hk hkn hF) hF.1 hp
    have hl:=hN3 n h0.2.2.2.1 k hk hkn hlo F hF
    have he:X-s=n-k:=by dsimp [X,s];omega
    change F.card≤phaseExactI X s at hu
    unfold phaseExactI at hu
    rw [he] at hu
    omega
  · by_cases hhi:18*X≤100*s
    · have hR:R<0:=phaseExact_R_high hX hhi hs
      refine ⟨?_,fun h=>False.elim (by omega),fun h=>False.elim (by omega)⟩
      intro _
      have hp:=hN4 n h0.2.2.2.2 k hk hkn hhi F hF
      refine ⟨hp,?_⟩
      have hu:=phaseExact_pure_one_upper hk (extremal_card_two hk hkn hF) hF.1 hp
      change F.card≤phaseExactI X s at hu
      omega
    · have hb:ExactPhaseBand X s := ⟨hX,by omega,by omega⟩
      obtain ⟨hcard,hneg,hpos⟩:=hN1 n h0.2.1 k hk hkn hb F hF
      refine ⟨?_,hpos,?_⟩
      · intro hr
        have hp:=hneg hr
        refine ⟨hp,?_⟩
        have hu:=phaseExact_pure_one_upper hk (extremal_card_two hk hkn hF) hF.1 hp
        change F.card≤phaseExactI X s at hu
        omega
      · intro hr
        exact hN2 n h0.2.2.1 k hk hkn hb hr F hF

/-- Infinitely many genuinely attained ties. This is an exact Pell
recurrence, not an asymptotic claim about rounding the irrational root. -/
theorem phaseExact_infinitely_many_ties :
    ∀ B:ℕ,∃ n k:ℕ,B≤n ∧ 2≤k ∧ k<n ∧ phaseExactR (n-1) (k-1)=0 ∧
      ∃ G H:Finset (Finset ℕ),IsExtremalK k n G ∧ IsExtremalK k n H ∧
        (∀ S∈G,HasStep S 1) ∧ (apDir H 1).Nonempty ∧ (apDir H 2).Nonempty := by
  obtain ⟨N,hN⟩:=phaseExact_all_k_transition
  intro B
  obtain ⟨n,k,hn,hk,hkn,hR⟩:=phaseExact_Pell_unbounded (max B N)
  obtain ⟨F,hF⟩:=exists_extremal_k k n
  refine ⟨n,k,(le_max_left _ _).trans hn,hk,hkn,hR,?_⟩
  exact (hN n ((le_max_right _ _).trans hn) k hk hkn F hF).2.2 hR

end SimonovitsSos
#print axioms SimonovitsSos.phaseExact_all_k_transition
#print axioms SimonovitsSos.phaseExact_infinitely_many_ties
