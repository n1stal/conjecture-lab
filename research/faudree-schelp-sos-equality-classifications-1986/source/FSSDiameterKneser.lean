module
public import FSSDiameterDown

@[expose] public section
namespace FSS1986.DiameterProof
open Finset
open scoped Classical BigOperators
variable {α:Type*} [DecidableEq α]

/-- Connectivity of the uniform disjointness graph when the ground
has at least 2r+1 elements. Each Johnson exchange is a two-edge walk. -/
theorem kneser_constant {β:Type*} {S:Finset α} {r:ℕ}
    (hS:2*r+1≤S.card) (f:Finset α→β)
    (h:∀A B:Finset α,A⊆S→B⊆S→A.card=r→B.card=r→Disjoint A B→f A=f B)
    {A B:Finset α}(ha:A⊆S)(hb:B⊆S)(hca:A.card=r)(hcb:B.card=r):
    f A=f B := by
  classical
  let P:=fun n:ℕ=>∀A:Finset α,A⊆S→A.card=r→(A\B).card≤n→f A=f B
  have hp:∀n:ℕ,P n:=by
    intro n
    induction n with
    | zero =>
      intro A ha hc hn
      have he:A\B=∅:=card_eq_zero.mp (by omega)
      have hs:A⊆B:=by
        intro x hx
        by_contra hnx
        have hh:x∈A\B:=mem_sdiff.mpr ⟨hx,hnx⟩
        rw [he] at hh
        exact notMem_empty x hh
      have ee:A=B:=eq_of_subset_of_card_le hs (by omega)
      rw [ee]
    | succ n ih =>
      intro A ha hc hn
      by_cases e:A=B
      · rw [e]
      have hnot:¬A⊆B:=fun hsub=>e (eq_of_subset_of_card_le hsub (by omega))
      have hnot':¬B⊆A:=fun hsub=>e (eq_of_subset_of_card_le hsub (by omega)).symm
      obtain ⟨a,haa,haB⟩:=Finset.not_subset.mp hnot
      obtain ⟨b,hbb,hbA⟩:=Finset.not_subset.mp hnot'
      let A':=insert b (A.erase a)
      have haS: A'⊆S:=insert_subset (hb hbb) ((erase_subset a A).trans ha)
      have hcA':A'.card=r:=by
        change (insert b (A.erase a)).card=r
        rw [card_insert_of_notMem (fun hh=>hbA (mem_erase.mp hh).2),card_erase_of_mem haa]
        have hp:0<A.card:=card_pos.mpr ⟨a,haa⟩
        omega
      have hU : A∪A'=insert b A:=by
        ext x
        simp only [A',mem_union,mem_insert,mem_erase]
        tauto
      have hUC:(A∪A').card=r+1:=by rw [hU,card_insert_of_notMem hbA,hc]
      have hUsub:A∪A'⊆S:=union_subset ha haS
      have hcom : r≤(S\(A∪A')).card:=by
        rw [card_sdiff_of_subset hUsub,hUC]
        omega
      obtain ⟨C,hC,hcC⟩:=exists_subset_card_eq hcom
      have hcS:C⊆S:=hC.trans sdiff_subset
      have hdisA:Disjoint A C:=disjoint_left.mpr fun x hA hCx=>
        (mem_sdiff.mp (hC hCx)).2 (mem_union_left _ hA)
      have hdisA':Disjoint A' C:=disjoint_left.mpr fun x hA' hCx=>
        (mem_sdiff.mp (hC hCx)).2 (mem_union_right _ hA')
      have hEq:A'\B=(A\B).erase a:=by
        ext x
        simp only [A',mem_sdiff,mem_insert,mem_erase]
        constructor
        · rintro ⟨hx,hnx⟩
          rcases hx with e|hx
          · exact (hnx (e.symm ▸ hbb)).elim
          · exact ⟨hx.1,hx.2,hnx⟩
        · rintro ⟨hna,hx,hnx⟩
          exact ⟨Or.inr ⟨hna,hx⟩,hnx⟩
      have hCsmall:(A'\B).card≤n:=by
        rw [hEq,card_erase_of_mem (mem_sdiff.mpr ⟨haa,haB⟩)]
        omega
      exact (h A C ha hcS hc hcC hdisA).trans ((h A' C haS hcS hcA' hcC hdisA').symm.trans
        (ih A' haS hcA' hCsmall))
  exact hp _ A ha hca le_rfl

end FSS1986.DiameterProof
