module
public import TDSource
public import TDLeafFinal

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V:Type*} [LinearOrder V]

theorem cutoff_one_strong {S:Finset V}{E:Finset (V×V)}{A:Finset V}
    (hG:GraphValid S E)(hc:Connected S E)(hn:3≤S.card)
    (hA:Optimal S E A) {v:V}(hv:v∈S\A)(h1:deg S E v=1) :
    ∃D:Finset V,TD S E D ∧ D.card≤A.card := by
  classical
  have hmin := connected_min hG hc (by omega)
  have hgood := connected_good hG hc (by omega)
  have hmass : mass S E A=A.card := by
    unfold mass
    have hdeg (w:V)(hw:w∈A):deg S E w=1 := by
      have hh:=optimal_order hA hw hv
      have hp:=hmin w (hA.1.1 hw)
      omega
    rw [sum_congr rfl hdeg]
    simp
  have hslack:=cutoff_slack hA hv
  have hE:=connected_order_le_edges hG hc ⟨v,(mem_sdiff.mp hv).1⟩
  have hpart:=card_sdiff_add_card_eq_card hA.1.1
  have hp:0<(S\A).card:=card_pos.mpr ⟨v,hv⟩
  have ha:A.card≤E.card := by have h:=hA.1.2; change mass S E A≤E.card at h; omega
  have hcard:(S\A).card=1 := by omega
  obtain ⟨w,hw⟩:=card_pos.mp (show 0<A.card by omega)
  have hsingle : S\A={v} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr hv)
    simp [hcard]
  have hAdeg (x:V)(hx:x∈A):deg S E x=1 := by
    have hh:=optimal_order hA hx hv
    have hp:=hmin x (hA.1.1 hx)
    omega
  have hnbr (x:V)(hx:x∈A):Adj E x v := by
    obtain ⟨y,hy,hxy⟩:=deg_pos_iff.mp (by rw [hAdeg x hx])
    have hyA : y∉A := by
      intro h
      have hh:=hgood.2.2 x y hxy
      rw [hAdeg x hx,hAdeg y h] at hh
      omega
    have hys:=mem_sdiff.mpr ⟨hy,hyA⟩
    rw [hsingle,mem_singleton] at hys
    rwa [hys] at hxy
  have hvs: v∈S := (mem_sdiff.mp hv).1
  have hws: w∈S :=hA.1.1 hw
  have hD : ({v,w}:Finset V)⊆S := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · rwa [h]
    · rwa [mem_singleton.mp h]
  refine ⟨{v,w},⟨hD,?_⟩,?_⟩
  · intro x hx
    by_cases hxA:x∈A
    · exact ⟨v,mem_insert_self _ _,hnbr x hxA⟩
    · have h:=mem_sdiff.mpr ⟨hx,hxA⟩
      rw [hsingle,mem_singleton] at h
      exact ⟨w,by simp,by rw [h]; exact adj_symm (hnbr w hw)⟩
  · have hcc:=card_insert_le v ({w}:Finset V)
    rw [card_singleton] at hcc
    omega

theorem graffiti299_finite (S:Finset V)(E:Finset (V×V))
    (hG:GraphValid S E)(hc:Connected S E)(hn:3≤S.card):
    totalDominationNumber S E≤annihilationNumber S E+(S.filter fun v=>deg S E v=2).card := by
  classical
  have hvz : BoundedVizing V := bounded_vizing
  by_cases h2 : ∃v∈S,deg S E v=2
  · obtain ⟨v,hv,hdeg⟩:=h2
    have hp:0<(S.filter fun v=>deg S E v=2).card:=card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hdeg⟩⟩
    have h:=total_domination_annihilation_from_vizing hvz S E hG hc (by omega)
    omega
  push Not at h2
  obtain ⟨A,hA⟩:=optimal_exists S E
  have hmin:=connected_min hG hc (by omega)
  obtain ⟨v,hv,hcmin⟩:=cutoff_exists hG (connected_edge_nonempty hG hc (by omega)) hA
  have hpos:=hmin v (mem_sdiff.mp hv).1
  have hne:=h2 v (mem_sdiff.mp hv).1
  have hD:∃D:Finset V,TD S E D ∧ D.card≤A.card := by
    by_cases h1:deg S E v=1
    · exact cutoff_one_strong hG hc hn hA hv h1
    · exact cutoff_ge_three hvz (connected_good hG hc (by omega)) hA hv hcmin (by omega)
  obtain ⟨D,hD,hcard⟩:=hD
  rw [annihilationNumber_eq hA]
  have h:=domination_number_le hD
  omega

universe u

theorem graffiti299_simple {V:Type u} [hF:Fintype V] [hL:LinearOrder V] (G:SimpleGraph V)
    [hAdj:DecidableRel G.Adj](hc:G.Connected)(hn:3≤Fintype.card V) :
    simpleTD G ≤ simpleAnn G+((univ:Finset V).filter fun v=>G.degree v=2).card := by
  rw [←simple_td_eq G,←simple_ann_eq G]
  have h:=graffiti299_finite (univ:Finset V) (orderedEdgeSet G) (ordered_graphValid G) (ordered_connected G hc) (by simpa using hn)
  simpa only [ordered_degree] using h

#print axioms graffiti299_simple
end TotalAnnihilation
