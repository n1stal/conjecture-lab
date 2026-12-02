module
public import TDMixed

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

theorem pair_inc_other (A:Finset I) (H:I→Finset V) (v:V) (i:I)
    (hi:i∈inc A H v) (hpair:(H i).card=2) (hd:incCost A H v≤3) :
    (inc A H v).card≤2 ∧
      (∀j∈inc A H v,j≠i→edgeCost (H j)=1) ∧
      (2≤(inc A H v).card→3≤incCost A H v) := by
  have hsp := weightSum_split (A:=inc A H v) (J:={i}) H (singleton_subset_iff.mpr hi)
  simp only [sdiff_singleton_eq_erase] at hsp
  have hw : weightSum ({i}:Finset I) H=2 := by simp [weightSum,edgeCost_pair hpair]
  rw [hw] at hsp
  have hcard := weightSum_card ((inc A H v).erase i) H
  have he := card_erase_of_mem hi
  have hcost : weightSum (inc A H v) H≤3 := hd
  have hpos : 0<(inc A H v).card := card_pos.mpr ⟨i,hi⟩
  constructor
  · omega
  constructor
  · intro j hj hn
    have hm : j∈(inc A H v).erase i := mem_erase.mpr ⟨hn,hj⟩
    have hh : edgeCost (H j)≤weightSum ((inc A H v).erase i) H :=
      single_le_sum (fun a _ => Nat.zero_le (edgeCost (H a))) hm
    have hp := edgeCost_pos (H j)
    omega
  · intro h
    change 3≤weightSum (inc A H v) H
    omega

theorem mixed_pair_good (S:Finset V) (A:Finset I) (H:I→Finset V)
    (hsub:∀i∈A,H i⊆S) (hpos:∀i∈A,1≤(H i).card)
    (i:I) (hi:i∈A) (x y:V) (hn:x≠y) (hxy:H i={x,y})
    (hd:∀v,incCost A H v≤3)
    (hgood:2≤(inc A H x).card ∨ (inc A H y).card=1)
    (hind:∀B:Finset I,B.card<A.card→∀ (S':Finset V)(H':I→Finset V),
      (∀i∈B,H' i⊆S')→(∀i∈B,1≤(H' i).card)→MixedCover S' B H') :
    MixedCover S A H := by
  classical
  have hpair : (H i).card=2 := by simp [hxy,card_pair hn]
  have hix : i∈inc A H x := mem_filter.mpr ⟨hi,by simp [hxy]⟩
  have hiy : i∈inc A H y := mem_filter.mpr ⟨hi,by simp [hxy]⟩
  have hxS := hsub i hi (mem_filter.mp hix).2
  have hyS := hsub i hi (mem_filter.mp hiy).2
  let J := inc A H x
  let A' := A\J
  let S' := S\{x,y}
  let H' : I→Finset V := fun j => H j\{x,y}
  have hJ : J⊆A := filter_subset _ _
  have hless : A'.card<A.card := by
    have h := card_sdiff_add_card_eq_card hJ
    have hp := card_pos.mpr (show J.Nonempty from ⟨i,hix⟩)
    dsimp [A']
    omega
  have hs' : ∀j∈A',H' j⊆S' := by
    intro j hj v hv
    exact mem_sdiff.mpr ⟨hsub j (mem_sdiff.mp hj).1 (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩
  obtain ⟨hxc,hxo,hx3⟩ := pair_inc_other A H x i hix hpair (hd x)
  obtain ⟨hyc,hyo,hy3⟩ := pair_inc_other A H y i hiy hpair (hd y)
  have hnx (j:I) (hj:j∈A') : x∉H j := by
    intro h
    exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)
  have hne (j:I) (hj:j∈A') : j≠i := fun e => (mem_sdiff.mp hj).2 (e ▸ hix)
  have hErase (j:I) (hj:j∈A') : H' j=(H j).erase y := by
    ext v
    simp only [H',mem_sdiff,mem_insert,mem_singleton,not_or,mem_erase]
    exact ⟨fun h=>⟨h.2.2,h.1⟩,fun h=>⟨h.2,fun e=>hnx j hj (e ▸ h.2),h.1⟩⟩
  have hY (j:I) (hj:j∈A') (hy:y∈H j) : 3≤(H j).card := by
    have hc := hyo j (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,hy⟩) (hne j hj)
    have hp := hpos j (mem_sdiff.mp hj).1
    unfold edgeCost at hc
    split_ifs at hc <;> omega
  have hpos' (j:I) (hj:j∈A') : 1≤(H' j).card := by
    rw [hErase j hj]
    by_cases hy:y∈H j
    · have hp := hY j hj hy
      rw [card_erase_of_mem hy]
      omega
    · rw [erase_eq_of_notMem hy]
      exact hpos j (mem_sdiff.mp hj).1
  have hw' (j:I) (hj:j∈A') : edgeCost (H' j)≤edgeCost (H j)+(if y∈H j then 1 else 0) := by
    rw [hErase j hj]
    by_cases hy:y∈H j
    · rw [ite_eq_left hy]
      have hp := hY j hj hy
      have hp' := card_erase_of_mem hy
      unfold edgeCost
      split_ifs <;> omega
    · simp [hy]
  have hW' : weightSum A' H'≤weightSum A' H+(inc A' H y).card := by
    unfold weightSum
    calc
      _ ≤ ∑ j∈A', (edgeCost (H j)+(if y∈H j then 1 else 0)) := sum_le_sum hw'
      _ = _ := by rw [sum_add_distrib,inc,card_filter]
  have hsubY : inc A' H y ⊆ (inc A H y).erase i := by
    intro j hj
    obtain ⟨hj',hy⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨hne j hj',mem_filter.mpr ⟨(mem_sdiff.mp hj').1,hy⟩⟩
  have hcardY := card_le_card hsubY
  rw [card_erase_of_mem hiy] at hcardY
  have hgain : 2+(inc A' H y).card ≤weightSum J H := by
    have hw : 2≤weightSum J H := by
      simpa [weightSum,J,edgeCost_pair hpair] using (single_le_sum
        (fun j _ => Nat.zero_le (edgeCost (H j))) hix)
    rcases hgood with h|h
    · have hx : 3≤weightSum J H := hx3 h
      omega
    · omega
  obtain ⟨T,hT,hh,hcost⟩ := hind A' hless S' H' hs' hpos'
  refine ⟨insert x T,insert_subset hxS (hT.trans sdiff_subset),?_,?_⟩
  · intro j hj
    by_cases he:j∈J
    · exact ⟨x,mem_insert_self _ _,(mem_filter.mp he).2⟩
    · obtain ⟨v,hv,hvj⟩ := hh j (mem_sdiff.mpr ⟨hj,he⟩)
      exact ⟨v,mem_insert_of_mem hv,(mem_sdiff.mp hvj).1⟩
  · have hS : ({x,y}:Finset V)⊆S := by
      intro v hv
      rcases mem_insert.mp hv with e|e
      · simpa [e] using hxS
      · simpa [mem_singleton.mp e] using hyS
    have hSS := card_sdiff_add_card_eq_card hS
    rw [card_pair hn] at hSS
    have hSS' : S'.card+2=S.card := hSS
    have hW := weightSum_split H hJ
    have hW0 : weightSum A' H+weightSum J H=weightSum A H := hW
    have hc := card_insert_le x T
    omega

#print axioms pair_inc_other
#print axioms mixed_pair_good
end TotalAnnihilation
