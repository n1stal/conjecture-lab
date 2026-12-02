module
public import TDMixedPair

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

theorem mixed_cover (S:Finset V) (A:Finset I) (H:I→Finset V)
    (hsub:∀i∈A,H i⊆S) (hpos:∀i∈A,1≤(H i).card) : MixedCover S A H := by
  classical
  induction hA:A.card using Nat.strong_induction_on generalizing S A H with
  | ind n ih =>
    have hind:∀B:Finset I,B.card<A.card→∀ (S':Finset V)(H':I→Finset V),
      (∀i∈B,H' i⊆S')→(∀i∈B,1≤(H' i).card)→MixedCover S' B H' := by
      intro B hlt S' H' hs' hp'
      exact ih B.card (by omega) S' B H' hs' hp' rfl
    by_cases hbig : ∃v,4≤incCost A H v
    · obtain ⟨v,hv⟩ := hbig
      exact mixed_large_inc S A H hsub hpos v hv hind
    push Not at hbig
    have hd (v:V) : incCost A H v≤3 := by have := hbig v; omega
    have h2 (i:I) (hi:i∈A):2≤(H i).card := by
      by_contra! h
      have h1:(H i).card=1 := by have := hpos i hi; omega
      obtain ⟨v,hv⟩ := card_pos.mp (show 0<(H i).card by omega)
      have hv' : i∈inc A H v := mem_filter.mpr ⟨hi,hv⟩
      have hsingle : edgeCost (H i)≤incCost A H v :=
        single_le_sum (fun j _=>Nat.zero_le (edgeCost (H j))) hv'
      have hh := hd v
      simp [edgeCost,h1] at hsingle
      omega
    by_cases hp : ∃ i∈A,(H i).card=2
    · obtain ⟨i,hi,hic⟩ := hp
      obtain ⟨x,y,hn,hxy⟩ := card_eq_two.mp hic
      by_cases hx:2≤(inc A H x).card
      · exact mixed_pair_good S A H hsub hpos i hi x y hn hxy hd (Or.inl hx) hind
      · have hix:i∈inc A H x := mem_filter.mpr ⟨hi,by simp [hxy]⟩
        have hpx:0<(inc A H x).card := card_pos.mpr ⟨i,hix⟩
        exact mixed_pair_good S A H hsub hpos i hi y x hn.symm (by simpa [pair_comm] using hxy) hd (Or.inr (by omega)) hind
    push Not at hp
    exact mixed_no_pairs S A H hsub (fun i hi=>by have := h2 i hi; have := hp i hi; omega)
      (fun v=> (incCost_card_le A H v).trans (hd v))

#print axioms mixed_cover
end TotalAnnihilation
