module
public import TDDegreeTwo

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type*} [LinearOrder V]

theorem connected_min {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)
    (hc:Connected S E)(hn:2≤S.card):∀v∈S,1≤deg S E v:=by
  intro v hv
  have hne:(S.erase v).Nonempty:=by
    apply card_pos.mp
    rw[card_erase_of_mem hv]
    omega
  obtain ⟨w,hw⟩:=hne
  have hpath:=hc w (mem_of_mem_erase hw) v hv
  have hwv:w≠v:=(mem_erase.mp hw).1
  have hlen:=depth_path hc (mem_of_mem_erase hw) hv
  have hd:=depth_pos hc (mem_of_mem_erase hw) hv hwv.symm
  obtain ⟨u,hu,ha,_⟩:=exists_parent hG hc (mem_of_mem_erase hw) hv hwv.symm
  exact deg_pos_iff.mpr ⟨u,hu,adj_symm ha⟩

theorem connected_edge_nonempty {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)
    (hc:Connected S E)(hn:2≤S.card):E.Nonempty:=by
  obtain ⟨v,hv⟩:=card_pos.mp (show 0<S.card by omega)
  obtain ⟨u,_,ha⟩:=deg_pos_iff.mp (connected_min hG hc hn v hv)
  exact ⟨edgeOf v u,(adj_iff_edge hG _ _).1 ha⟩

theorem connected_good {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)
    (hc:Connected S E)(hn:3≤S.card):Good S E:=by
  have hmin:=connected_min hG hc (by omega)
  refine ⟨hG,hmin,?_⟩
  intro u v ha
  have hu: u∈S:=(adj_mem hG ha).1
  have hv: v∈S:=(adj_mem hG ha).2.1
  have huv:= (adj_mem hG ha).2.2
  by_contra! hn'
  have hdu:deg S E u=1:=by have h1:=hmin u hu;have h2:=hmin v hv;omega
  have hdv:deg S E v=1:=by have h1:=hmin u hu;have h2:=hmin v hv;omega
  have hU:=nbr_eq_singleton hG ha hdu
  have hV:=nbr_eq_singleton hG (adj_symm ha) hdv
  have hpath : ∀x,Relation.ReflTransGen (Adj E) u x→x=u∨x=v:=by
    intro x hp
    induction hp with
    | refl=>exact Or.inl rfl
    | @tail a b _ he ih =>
      rcases ih with h1|h1
      · rw[h1] at he
        have hb:b∈nbr S E u:=(nbr_mem hG _ _).2 he
        rw[hU] at hb
        exact Or.inr (mem_singleton.mp hb)
      · rw[h1] at he
        have hb:b∈nbr S E v:=(nbr_mem hG _ _).2 he
        rw[hV] at hb
        exact Or.inl (mem_singleton.mp hb)
  have hsub:S⊆({u,v}:Finset V):=by
    intro x hx
    have hp:=hpath x (hc u hu x hx)
    simpa using hp
  have hCard:=card_le_card hsub
  simp[huv] at hCard
  omega

theorem degree_le_order {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E){v:V}(hv:v∈S):
    deg S E v≤S.card-1:=by
  have hsub:nbr S E v⊆S.erase v:=by
    intro x hx
    refine mem_erase.mpr ⟨?_,nbr_subset _ hx⟩
    intro he
    subst x
    exact nbr_self_not hG v hx
  rw[←card_erase_of_mem hv]
  exact card_le_card hsub

theorem connected_order_le_edges {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)
    (hc:Connected S E)(hS:S.Nonempty):S.card≤E.card+1:=by
  obtain ⟨v,hv⟩:=hS
  have hp:=card_le_card (parents_subset hG hc v hv)
  rw[parents_card] at hp
  have hpos:=card_pos.mpr ⟨v,hv⟩
  omega

noncomputable def annihilationNumber (S:Finset V)(E:Finset (V×V)):ℕ:=by
  classical
  exact (S.powerset.filter (fun A=>Annihilates S E A)).sup Finset.card

noncomputable def totalDominationNumber (S:Finset V)(E:Finset (V×V)):ℕ:=
  sInf {n|∃D:Finset V,TD S E D∧D.card=n}

theorem annihilationNumber_eq {S:Finset V}{E:Finset (V×V)}{A:Finset V}(h:Optimal S E A):
    annihilationNumber S E=A.card:=by
  classical
  unfold annihilationNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro B hB
    exact h.2.1 B (mem_filter.mp hB).2
  · exact le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr h.1.1,h.1⟩)

theorem domination_number_le {S:Finset V}{E:Finset (V×V)}{D:Finset V}(hD:TD S E D):
    totalDominationNumber S E≤D.card :=
  Nat.sInf_le ⟨D,hD,rfl⟩

theorem conjecture_from_bounded_vizing (hvz:BoundedVizing V)
    (S:Finset V)(E:Finset (V×V))(hG:GraphValid S E)(hc:Connected S E)(hn:2≤S.card):
    ∃D A,TD S E D∧Optimal S E A∧D.card≤A.card+1:=by
  classical
  obtain ⟨A,hA⟩:=optimal_exists S E
  have hminG:=connected_min hG hc hn
  have hE:=connected_edge_nonempty hG hc hn
  obtain ⟨v,hv,hmin⟩:=cutoff_exists hG hE hA
  have hdpos:=hminG v (mem_sdiff.mp hv).1
  by_cases h1:deg S E v=1
  · have hS:S.Nonempty:=⟨v,(mem_sdiff.mp hv).1⟩
    have hTd:TD S E S:=⟨Subset.rfl,fun v hv=>deg_pos_iff.mp (hminG v hv)⟩
    have hslack:=cutoff_slack hA hv
    have hMass:mass S E A=A.card:=by
      unfold mass
      have hMass:∀w∈A,deg S E w=1:=by
        intro w hw
        have hle:=optimal_order hA hw hv
        have hge:=hminG w (hA.1.1 hw)
        omega
      rw[sum_congr (s₁:=A) rfl hMass]
      simp
    have hCard:=connected_order_le_edges hG hc hS
    exact ⟨S,A,hTd,hA,by omega⟩
  · by_cases h2:deg S E v=2
    · obtain ⟨D,hD,hbound⟩:=cutoff_two hG hminG hc hA hv hmin h2
      exact ⟨D,A,hD,hA,hbound⟩
    · have hDeg:=degree_le_order hG (mem_sdiff.mp hv).1
      have hGood:=connected_good hG hc (by omega)
      obtain ⟨D,hD,hbound⟩:=cutoff_ge_three hvz hGood hA hv hmin (by omega)
      exact ⟨D,A,hD,hA,by omega⟩

theorem total_domination_annihilation_from_vizing (hvz:BoundedVizing V)
    (S:Finset V)(E:Finset (V×V))(hG:GraphValid S E)(hc:Connected S E)(hn:2≤S.card):
    totalDominationNumber S E≤annihilationNumber S E+1:=by
  obtain ⟨D,A,hD,hA,hB⟩:=conjecture_from_bounded_vizing hvz S E hG hc hn
  rw[annihilationNumber_eq hA]
  exact (domination_number_le hD).trans hB

#print axioms total_domination_annihilation_from_vizing
end TotalAnnihilation
