module
public import AnchorCard
public import QueryEventEquiv
public import GenusAsymptotic
public import ProfileTransport
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section
set_option linter.unusedSectionVars false
variable {E E':Type*}[Fintype E][DecidableEq E][Fintype E'][DecidableEq E']

theorem common_anchors (M:Matroid E)(M':Matroid E')
    (hM:M.E=Set.univ)(hM':M'.E=Set.univ)
    (he:genusTutte M (reconGenus (coreClasses M).card)=genusTutte M' (reconGenus (coreClasses M).card)) :
    ∃ s:Fin (coreClasses M).card→ℕ,
      ∃ a:AnchorData M (coreClasses M).card s,
      ∃ a':AnchorData M' (coreClasses M).card s,
        (loopGroup M).card=(loopGroup M').card ∧
        (coloopGroup M).card=(coloopGroup M').card ∧
        ∀ J:Finset (Fin (coreClasses M).card),labelledRank M a.val J=labelledRank M' a'.val J := by
  let m:=(coreClasses M).card
  let d:=Nat.log2 (m.factorial)+1
  have hgd:reconGenus m=(m+3)+d:=by simp [reconGenus,d]; omega
  have he':genusTutte M ((m+3)+d)=genusTutte M' ((m+3)+d):=by
    rw [←hgd]
    exact he
  have hk:0<(m+3)+d:=by omega
  have hn:=card_eq_of_genus M M' hM hM' hk he'
  have hr:=rank_eq_of_genus M M' hk he'
  have hl:(loopGroup M).card=(loopGroup M').card:=by
    rw [loopGroup_nat_card,loopGroup_nat_card]
    exact genus_loop_count_eq M M' hM hM' hk he'
  have hc:(coloopGroup M).card=(coloopGroup M').card:=by
    rw [coloopGroup_nat_card,coloopGroup_nat_card]
    exact genus_coloop_count_eq M M' hM hM' hk he'
  obtain ⟨s,hs⟩:=anchor_data_exists M
  have hA:Nonempty (AnchorData M m s):=hs
  obtain ⟨a₀⟩:=hA
  have hNonempty:Nonempty (AnchorData M m s):=⟨a₀⟩
  have hsizes:=anchor_sizes M hM a₀
  have hsizes':(∑i,s i)+(loopGroup M').card+(coloopGroup M').card=Fintype.card E':=by
    rw [←hl,←hc,←hn]
    exact hsizes
  let f:AnchorData M m s→Finset (Fin m)→ℕ:=fun a=>labelledRank M a.val
  let f':AnchorData M' m s→Finset (Fin m)→ℕ:=fun a=>labelledRank M' a.val
  have hMarg(J:Finset (Finset (Fin m)))(hJ:J.card≤d)(v:Finset (Fin m)→ℕ):
      agreementCnt f J v=agreementCnt f' J v:=by
    let P:=(fullPredicate s (loopGroup M).card (coloopGroup M).card (Fintype.card E) M.eRank.toNat
      (requestOf J d) v)
    have hevt:=general_event_eq M M' hk he' P
    have h₁:=Nat.card_congr (query_event_equiv M hM hsizes J d hJ v)
    have h₂:=Nat.card_congr (query_event_equiv M' hM' hsizes' J d hJ v)
    change Nat.card {A:Tuple E ((m+3)+d) // P (genusProfile M A)}=agreementCnt f J v at h₁
    change Nat.card {A:Tuple E' ((m+3)+d) // fullPredicate s (loopGroup M').card (coloopGroup M').card (Fintype.card E') M'.eRank.toNat (requestOf J d) v (genusProfile M' A)}=agreementCnt f' J v at h₂
    rw [←hl,←hc,←hn,←hr] at h₂
    exact h₁.symm.trans (hevt.trans h₂)
  have hcard₁:Fintype.card (AnchorData M m s)≤m.factorial:=by
    rw [←Nat.card_eq_fintype_card]
    exact anchor_card_le_factorial M m s
  have hcard₂:Fintype.card (AnchorData M' m s)≤m.factorial:=by
    rw [←Nat.card_eq_fintype_card]
    exact anchor_card_le_factorial M' m s
  have hfac:m.factorial<2^d:=by
    have h:=reconGenus_factorial m
    rw [hgd,show (m+3+d)-(m+3)=d by omega] at h
    exact h
  have hcard:Fintype.card (AnchorData M m s)+Fintype.card (AnchorData M' m s)<2^(d+1):=by
    rw [pow_succ]
    omega
  obtain ⟨a,a',h⟩:=marginal_common d f f' hMarg hcard
  exact ⟨s,a,a',hl,hc,fun J=>congrFun h J⟩

#print axioms common_anchors
end
end GenusTutteStep
