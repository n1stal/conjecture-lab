module
public import FajtPair
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}

@[simp] theorem mem_type {u a x:V} :
    x∈sharedType G U u a ↔ x∈privateClass G U u ∧ ¬G.Adj a x := Finset.mem_filter

theorem type_nonempty (H:AnchorFacts G U) {u v a:V} (hu:u∈U) (huv:u≠v)
    (ha:a∈sharedClass G U u v) : (sharedType G U u a).Nonempty := by
  obtain ⟨x,hx,hn⟩ := private_nonadj_exists H hu
    (fun h=>Finset.disjoint_left.mp (private_shared_disjoint u u v huv) h ha)
  exact ⟨x,mem_type.mpr ⟨hx,hn⟩⟩

theorem type_fits (hU:MaxInd G U) {u v a:V} (huv:u≠v)
    (ha:a∈sharedClass G U u v) :
    sharedType G U u a⊆(privateClass G U u).erase u := by
  intro x hx
  obtain ⟨hxp,hxn⟩ := mem_type.mp hx
  apply Finset.mem_erase.mpr
  refine ⟨?_,hxp⟩
  intro h
  subst x
  exact hxn (shared_adj_anchors hU.1 huv ha).1

theorem pair_non_split (_hU:MaxInd G U) {u v a:V} (huv:u≠v)
    (ha:a∈sharedClass G U u v) :
    pairNon G (pairBlock G U u v) a =
      sharedType G U u a ∪ sharedType G U v a ∪ pairNon G (sharedClass G U u v) a := by
  ext x
  simp only [pairNon,Finset.mem_filter,pairBlock,Finset.mem_union,mem_type]
  have hne1 : x∈privateClass G U u→x≠a := by
    intro hx he; subst x
    exact Finset.disjoint_left.mp (private_shared_disjoint u u v huv) hx ha
  have hne2 : x∈privateClass G U v→x≠a := by
    intro hx he; subst x
    exact Finset.disjoint_left.mp (private_shared_disjoint v u v huv) hx ha
  constructor
  · rintro ⟨((hx|hx)|hx),hn,hna⟩
    · exact Or.inl (Or.inl ⟨hx,hna⟩)
    · exact Or.inl (Or.inr ⟨hx,hna⟩)
    · exact Or.inr ⟨hx,hn,hna⟩
  · rintro ((⟨hx,hna⟩|⟨hx,hna⟩)|⟨hx,hn,hna⟩)
    · exact ⟨Or.inl (Or.inl hx),hne1 hx,hna⟩
    · exact ⟨Or.inl (Or.inr hx),hne2 hx,hna⟩
    · exact ⟨Or.inr hx,hn,hna⟩

theorem pair_non_split_card (hT:Tight G) (hU:MaxInd G U) {u v a:V}
    (hu:u∈U) (hv:v∈U) (huv:u≠v) (ha:a∈sharedClass G U u v) :
    (sharedType G U u a).card+(sharedType G U v a).card+
    (pairNon G (sharedClass G U u v) a).card=omega G := by
  have h := pair_non_card hT hU hu hv huv (Finset.mem_union_right _ ha)
  rw [pair_non_split hU huv ha] at h
  have hd1 : Disjoint (sharedType G U u a) (sharedType G U v a) :=
    (private_disjoint huv).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hd2 : Disjoint (sharedType G U u a) (pairNon G (sharedClass G U u v) a) :=
    (private_shared_disjoint u u v huv).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hd3 : Disjoint (sharedType G U v a) (pairNon G (sharedClass G U u v) a) :=
    (private_shared_disjoint v u v huv).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd2,hd3⟩),
    Finset.card_union_of_disjoint hd1] at h
  exact h

theorem pair_lower_side (hT:Tight G) (hU:MaxInd G U) {u v a x:V}
    (hu:u∈U) (hv:v∈U) (huv:u≠v) (ha:a∈sharedClass G U u v)
    (hx:x∈sharedType G U u a) :
    (sharedType G U v a).card+(pairNon G (sharedClass G U u v) a).card ≤
    (sharedClass G U u v).card := by
  let Cu:=privateClass G U u
  let Cv:=privateClass G U v
  let S:=sharedClass G U u v
  let D:=pairNon G S a
  let B:=sharedType G U v a
  let P:=pairBlock G U u v
  have hxp : x∈Cu := (mem_type.mp hx).1
  have hxa0 : ¬G.Adj a x := (mem_type.mp hx).2
  have hxP : x∈P := Finset.mem_union_left _ (Finset.mem_union_left _ hxp)
  have haP : a∈P := Finset.mem_union_right _ ha
  have hxa:x≠a := fun he=>Finset.disjoint_left.mp (private_shared_disjoint u u v huv) (he ▸ hxp) ha
  have hsub : pairNon G P x⊆(Cv\B)∪(S\D) := by
    intro y hy
    obtain ⟨hyP,hyx,hxy⟩ := Finset.mem_filter.mp hy
    have hcases : y∈Cu∨y∈Cv∨y∈S := by
      simpa only [P,pairBlock,Finset.mem_union,or_assoc] using hyP
    rcases hcases with hyu|hyv|hys
    · exact False.elim (hxy (private_clique hU hu x hxp y hyu (Ne.symm hyx)))
    · apply Finset.mem_union_left
      apply Finset.mem_sdiff.mpr
      refine ⟨hyv,?_⟩
      intro hyB
      have hya0 := (mem_type.mp hyB).2
      have hya : y≠a := fun he=>Finset.disjoint_left.mp (private_shared_disjoint v u v huv) (he ▸ hyv) ha
      exact hxy (pair_triple_adj hU hu hv haP hxP hyP hxa.symm hya.symm hyx.symm hxa0 hya0)
    · apply Finset.mem_union_right
      apply Finset.mem_sdiff.mpr
      refine ⟨hys,?_⟩
      intro hyD
      obtain ⟨_,hya,hya0⟩ := Finset.mem_filter.mp hyD
      exact hxy (pair_triple_adj hU hu hv haP hxP hyP hxa.symm hya.symm hyx.symm hxa0 hya0)
  have hcard := Finset.card_le_card hsub
  rw [pair_non_card hT hU hu hv huv hxP] at hcard
  have hBsub : B⊆Cv := Finset.filter_subset _ _
  have hDsub : D⊆S := Finset.filter_subset _ _
  have hdis : Disjoint (Cv\B) (S\D) :=
    (private_shared_disjoint v u v huv).mono Finset.sdiff_subset Finset.sdiff_subset
  rw [Finset.card_union_of_disjoint hdis,Finset.card_sdiff_of_subset hBsub,
      Finset.card_sdiff_of_subset hDsub] at hcard
  have hcv : Cv.card=omega G := (tight_anchor_facts hT hU).private_size v hv
  have hb := Finset.card_le_card hBsub
  have hd := Finset.card_le_card hDsub
  change B.card+D.card≤S.card
  omega

theorem positive_pair_large (hT:Tight G) (hU:MaxInd G U) {u v:V}
    (hu:u∈U) (hv:v∈U) (huv:u≠v) (hs:(sharedClass G U u v).Nonempty) :
    omega G ≤ 2*(sharedClass G U u v).card := by
  obtain ⟨a,ha⟩ := hs
  have H := tight_anchor_facts hT hU
  obtain ⟨x,hx⟩ := type_nonempty H hu huv ha
  have ha' : a∈sharedClass G U v u := shared_symm (G:=G) (U:=U) u v ▸ ha
  obtain ⟨y,hy⟩ := type_nonempty H hv huv.symm ha'
  have hx' := pair_lower_side hT hU hu hv huv ha hx
  have hy' := pair_lower_side hT hU hv hu huv.symm ha' hy
  rw [←shared_symm (G:=G) (U:=U) u v] at hy'
  have hsum := pair_non_split_card hT hU hu hv huv ha
  omega

#print axioms positive_pair_large
end Fajtlowicz
