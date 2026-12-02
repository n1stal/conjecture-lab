module
public import TDHairy

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V : Type*} [LinearOrder V]

def BoundedVizing (V:Type*) [LinearOrder V] : Prop :=
  ∀ (S:Finset V)(E:Finset (V×V))(d:ℕ),Good S E→3≤d→
    (∀v∈S,deg S E v≤d)→∃D:Finset V, TD S E D∧E.card≤d*(S.card-D.card)

theorem excess_from_vizing (hv:BoundedVizing V) (d:ℕ)(hd:3≤d)
    (S:Finset V)(E:Finset (V×V))(h:Good S E):
    ∃D:Finset V,TD S E D ∧ (E.card:ℤ)-excess S E d≤(d:ℤ)*(S.card-D.card) :=by
  classical
  have IH:∀ n:ℕ,∀(S:Finset V)(E:Finset (V×V)),S.card+E.card=n→Good S E→
      ∃D:Finset V,TD S E D∧(E.card:ℤ)-excess S E d≤(d:ℤ)*(S.card-D.card) :=by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S E heq h
      by_cases hmax:∀v∈S,deg S E v≤d
      · obtain ⟨D,hD,hB⟩:=hv S E d h hd hmax
        refine ⟨D,hD,?_⟩
        have hX:excess S E d=0:=by
          unfold excess
          apply sum_eq_zero
          intro x hx
          have hh:=hmax x hx
          omega
        rw[hX,sub_zero]
        have hC:=card_le_card hD.1
        exact_mod_cast (show E.card≤d*(S.card-D.card) from hB)
      · push Not at hmax
        obtain ⟨u,hu,hud⟩:=hmax
        by_cases hSafe:∃v,Adj E u v ∧ SafeNeighbor S E u v
        · obtain ⟨v,hv,hs⟩:=hSafe
          let e:=edgeOf u v
          have he:e∈E:=(adj_iff_edge h.1 _ _).1 hv
          have hnew:Good S (E.erase e):=erase_good h (by omega) hv hs
          have hsmall:S.card+(E.erase e).card<n:=by
            rw[card_erase_of_mem he]
            have hp:=card_pos.mpr ⟨e,he⟩
            omega
          obtain ⟨D,hD,hBound⟩:=ih _ hsmall S (E.erase e) rfl hnew
          refine ⟨D,td_mono hD (erase_subset _ _),?_⟩
          have hExc:excess S (E.erase e) d+1≤excess S E d:=erase_excess h.1 hv d hud
          have hcard:(E.erase e).card+1=E.card:=by
            rw[card_erase_of_mem he]
            have hp:=card_pos.mpr ⟨e,he⟩
            omega
          omega
        · have hns:∀v,Adj E u v→¬SafeNeighbor S E u v:=fun v ha hs=>hSafe ⟨v,ha,hs⟩
          obtain ⟨H,D,hH,hclosed,hD,hBound⟩:=hairy_component h hu d hd hud hns
          let T:=S\H
          let F:=restrictEdges E T
          have hsmall:T.card+F.card<n:=by
            have hHlt:T.card<S.card:=by
              unfold T
              have hsub:T⊆S:=sdiff_subset
              have hnot:S≠T:=by
                obtain ⟨x,hx⟩:=hH
                intro he
                have hxx:x∈T:=he ▸ hclosed.1 hx
                exact (mem_sdiff.mp (show x∈S\H from hxx)).2 hx
              exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hnot.symm⟩)
            have hF:F.card≤E.card:=card_le_card (filter_subset _ _)
            omega
          obtain ⟨D',hD',hBound'⟩:=ih _ hsmall T F rfl (closed_good h (complement_closed h.1 hclosed))
          exact ⟨D∪D',closed_combine h.1 hclosed d hD hD' hBound hBound'⟩
  exact IH _ S E rfl h

#print axioms excess_from_vizing
end TotalAnnihilation
