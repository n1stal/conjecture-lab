/- Exact nonstar interval-case ledger. All geometric inputs are actual
   finite-family facts proved separately in SecondMaxIntervalGeometry
   and the all-H lemma; this helper is not an endpoint claim. -/
module
public import SecondMaxWideLines

@[expose] public section
namespace Erdos272Eventual
open Finset Erdos272Prior
open scoped Classical

namespace APModels
variable {n c : ℕ} {D : Finset (Finset ℕ)} (M : APModels n c D)

lemma defectTickets_missing_right {J : Finset (Finset ℕ)}
    (hcI : c∈Icc 1 n) (hsub : ∀ S∈D,S⊆Icc 1 n)
    (hJne : J.Nonempty) (hJright : ∀ T∈J,∀ x∈T,c<x) :
    M.defectTickets⊆missingPairs n c J := by
  intro W hW
  have hlink := M.defectTicket_sub_link hcI hsub hW
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hW
  have hB := M.ticket_distance_bound hsub hd
  have hd0 := (M.positive_line_extents hd).1
  obtain ⟨T,hT⟩ := hJne
  exact Finset.mem_filter.mpr ⟨hlink,T,hT,by
    rw [Finset.disjoint_left]
    intro x hx hxt
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    have hh := hJright T hT x hxt
    rcases hx with rfl|rfl <;> omega⟩

end APModels

theorem second_interval_ledger {n c p a b u0 v0 : ℕ} {F : Finset (Finset ℕ)}
    (hcI : c∈Icc 1 n) (hF : Erdos272.IsArithInterSet n F)
    (hA3 : 3≤(secondAvoiders c F).card)
    (hcp : c<p) (hp : ∀ B∈secondAvoiders c F,p∈B)
    (hpair : ∀ S∈secondAvoiders c F,∀ T∈secondAvoiders c F,
      S≠T→IsInterval (S∩T))
    (hca : c<a) (hab : a≤b) (hbn : b≤n)
    (hcu : c<u0) (hua : u0≤a) (hbv : b≤v0) (hvn : v0≤n)
    (hsize : 200*max 1 (exteriorWidth n c a b)≤n)
    (hJne : ((secondAvoiders c F).filter IsInterval).Nonempty)
    (hcore : commonCore n ((secondAvoiders c F).filter IsInterval)=Icc a b)
    (hintervals : ∀ T∈(secondAvoiders c F).filter IsInterval,
      ∃ u v, u0≤u ∧ u≤a ∧ b≤v ∧ v≤v0 ∧ T=Icc u v)
    (hU : ∀ x∈Icc u0 v0,∃ T∈(secondAvoiders c F).filter IsInterval,x∈T)
    (hbadGeometry : ∀ S∈secondBad c (secondCentered c F)
      (missingPairs n c ((secondAvoiders c F).filter IsInterval)),
      ∃ W,IsWitnessPair S c W ∧ W∉chargedInteriorPairs a b u0 v0
        ((secondAvoiders c F).filter IsInterval)) :
    F.card≤n.choose 2+1 := by
  classical
  let A := secondAvoiders c F
  let G := secondCentered c F
  let J := A.filter IsInterval
  let R := A.filter (fun S=>¬IsInterval S)
  let U := commonCore n A
  let Q := missingPairs n c J
  let H := chargedInteriorPairs a b u0 v0 J
  let s := exteriorWidth n c a b
  let q0 := exteriorWidth n c u0 v0
  have hAF : A⊆F := Finset.filter_subset _ _
  have hGF : G⊆F := Finset.filter_subset _ _
  have hJA : J⊆A := Finset.filter_subset _ _
  have hJF : J⊆F := hJA.trans hAF
  have hAne : A.Nonempty := Finset.card_pos.mp (by change 3≤A.card at hA3; omega)
  have hno : ∀ B∈A,c∉B := fun B hB=>(Finset.mem_filter.mp hB).2
  have hsub : ∀ B∈A,B⊆Icc 1 n := fun B hB=>Finset.mem_powerset.mp (hF.1 (hAF hB))
  have hJI : ∀ B∈J,IsInterval B := fun B hB=>(Finset.mem_filter.mp hB).2
  have hJright : ∀ T∈J,∀ x∈T,c<x := by
    intro T hT x hx
    obtain ⟨u,v,hu,hua,hbv,hvv,he⟩ := hintervals T hT
    rw [he] at hx
    exact hcu.trans_le (hu.trans (Finset.mem_Icc.mp hx).1)
  have hcoreSub : ∀ T∈J,Icc a b⊆T := by
    intro T hT
    rw [←hcore]
    exact commonCore_sub_member hT
  have hUcard : U.card+s+1≤n := by
    have hO := omitted_core_card_sum hcI hAne hno
    have hQ := outside_core_sub_omitted (c := c) hJA hcore
    have hh := Finset.card_le_card hQ
    rw [outside_nonzero_card hcI hca hab hbn] at hh
    change s≤(omittedPoints n c A).card at hh
    change U.card+(omittedPoints n c A).card=n-1 at hO
    have hn : 1≤n := (Finset.mem_Icc.mp hcI).1.trans (Finset.mem_Icc.mp hcI).2
    omega
  have hJcard := interval_boundary_charge hua hab hbv hintervals
  have hRcard := noninterval_tip_outside_union hJA hJI hU hsub hno hp hpair
  rw [outside_nonzero_card hcI hcu (by omega : u0≤v0) hvn] at hRcard
  change R.card≤q0 at hRcard
  have hJR : J.card+R.card≤H.card+s+1 := by
    change J.card≤H.card+(a-u0)+(v0-b)+1 at hJcard
    unfold s q0 exteriorWidth at *
    omega
  have hcap := second_small_cap hF hAne
  obtain ⟨M,hbudget⟩ := second_centered_ledger hcI hF hcap
    (Finset.filter_subset _ _ : Q⊆linkPairs n c)
    (fun W hW=>missingPairs_forbid hF hJF (fun T hT=>hno T (hJA hT)) hW)
  have hAPF : secondAP G⊆F := (Finset.filter_subset _ _).trans hGF
  have hAPsub : ∀ S∈secondAP G,S⊆Icc 1 n :=
    fun S hS=>Finset.mem_powerset.mp (hF.1 (hAPF hS))
  have hcAP : ∀ S∈secondAP G,c∈S := fun S hS=>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
  have hAP : ∀ S∈secondAP G,¬IsCrooked S := fun S hS=>(Finset.mem_filter.mp hS).2.2
  let P := M.totalPairs
  let E := M.defectTickets
  let Bad := secondBad c G Q
  have hH : H⊆Q := chargedInteriorPairs_sub_missing hcu hua hab hbv hvn
  have hHcross : H⊆crossMissingPairs n c a b J := by
    intro W hW
    obtain ⟨u,v,hu,hua,hbv,hv,hI,he⟩ := chargedInteriorPairs_spec (by omega) hW
    refine Finset.mem_filter.mpr ⟨hH hW,u-1,v+1,?_⟩
    exact ⟨by omega,by omega,by omega,by omega,he⟩
  have hEsub : E⊆(Q\H)\P := by
    intro W hW
    have hWQ := M.defectTickets_missing_right hcI hAPsub hJne hJright hW
    have hWP : W∉P := fun hP=>Finset.disjoint_left.mp
      (M.defectTickets_disjoint_total hAPsub) hW hP
    have hWH : W∉H := by
      intro hW'
      obtain ⟨_,u,v,hcu',hua',hbv',hvn',he⟩ :=
        Finset.mem_filter.mp (hHcross hW')
      obtain ⟨d,hd,hWd⟩ := Finset.mem_image.mp hW
      have hdist := M.ticket_distance_bound hAPsub hd
      have hd0 := (M.positive_line_extents hd).1
      have hxu : u∈W := by rw [he];simp
      rw [←hWd] at hxu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hxu
      rcases hxu with h|h <;> omega
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hWQ,hWH⟩,hWP⟩
  have hBadF : Bad⊆F := (Finset.filter_subset _ _).trans hGF
  have hcBad : ∀ S∈Bad,c∈S := fun S hS=>(Finset.mem_filter.mp
    (Finset.mem_filter.mp hS).1).2
  have hw : ∀ S∈Bad,∃ W,IsWitnessPair S c W ∧ W∈(Q\H)\P := by
    intro S hS
    obtain ⟨hSG,hLg,hC,hall⟩ := Finset.mem_filter.mp hS
    obtain ⟨W,hW,hWH⟩ := hbadGeometry S hS
    exact ⟨W,hW,Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hall W hW,hWH⟩,
      M.witness_outside_AP_pool hF hAPF hcAP hAP (hBadF hS) (hcBad S hS) hC hW⟩⟩
  have hT := second_ticket_ledger hF hBadF hcBad hEsub (fun W hW=>M.defectTicket_good hAPsub hW) hw
  have hD := M.total_positive_line_charge hcI hca hab hbn hsize hAPsub hcoreSub hHcross
  have hEcard := M.defectTickets_card hAPsub
  have hpart := second_partition c F
  have hApart : J.card+R.card=A.card := by
    exact Finset.card_filter_add_card_filter_not (s := A) IsInterval
  have hQpart : (P∪Q).card=P.card+(H\P).card+((Q\H)\P).card := by
    have h1 : P∪(H\P)∪((Q\H)\P)=P∪Q := by
      ext x
      have hh : x∈H→x∈Q := fun hx => hH hx
      simp only [Finset.mem_union,Finset.mem_sdiff]
      tauto
    have hdis1 : Disjoint P (H\P) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact (Finset.mem_sdiff.mp hx').2 hx
    have hdis2 : Disjoint (P∪(H\P)) ((Q\H)\P) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rcases Finset.mem_union.mp hx with h|h
      · exact (Finset.mem_sdiff.mp hx').2 h
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx').1).2
          (Finset.mem_sdiff.mp h).1
    rw [←h1,Finset.card_union_of_disjoint hdis2,Finset.card_union_of_disjoint hdis1]
  have hHsplit : (H\P).card+(P∩H).card=H.card := by
    rw [Finset.inter_comm]
    exact Finset.card_sdiff_add_card_inter _ _
  have hbase := baseline_eq ((Finset.mem_Icc.mp hcI).1.trans (Finset.mem_Icc.mp hcI).2)
  change G.card+(P∪Q).card≤U.card+(n-1).choose 2+(secondAP G).card+Bad.card at hbudget
  rw [hQpart] at hbudget
  change Bad.card+E.card≤((Q\H)\P).card at hT
  change (secondAP G).card+(P∩H).card≤P.card+M.positiveLines.card at hD
  change E.card=M.positiveLines.card at hEcard
  change G.card+A.card=F.card at hpart
  omega

end Erdos272Eventual
