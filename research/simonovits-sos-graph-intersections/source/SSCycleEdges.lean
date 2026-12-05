module
public import SSCycleAtoms
@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

theorem cycle_edge_card {n:ℕ} {C:Graph n} (hc:OCycle C) : C.card=(osupp C).card :=by
  classical
  let arc (v:Vtx n) :=(neighbors C v).image (Prod.mk v)
  let dir := (osupp C).biUnion arc
  have hdis : (↑(osupp C):Set (Vtx n)).PairwiseDisjoint arc :=by
    intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨u,_,rfl⟩:=mem_image.mp he
    obtain ⟨v,_,hh⟩:=mem_image.mp hf
    exact hne (Prod.mk.inj hh).1.symm
  have harc (v:Vtx n) (hv:v∈osupp C) : (arc v).card=2 :=by
    dsimp [arc]
    have hI : Function.Injective (Prod.mk v : Vtx n→Edge n):=fun a b he=>(Prod.mk.inj he).2
    rw [card_image_of_injective _ hI]
    exact hc.regular _ hv
  have hcard : dir.card=(osupp C).card*2 :=by
    calc dir.card = ∑v∈osupp C,(arc v).card := Finset.card_biUnion hdis
         _ = ∑_v∈osupp C,2 := Finset.sum_congr rfl harc
         _ = _ := by simp
  have adje (a b:Vtx n) : (a,b)∈dir ↔ adj C a b :=by
    constructor
    · intro h;obtain ⟨v,hv,hp⟩:=mem_biUnion.mp h
      obtain ⟨w,hw,he⟩:=mem_image.mp hp
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
      exact mem_neighbors.mp hw
    · intro h
      exact mem_biUnion.mpr ⟨a,osupp_of_adj (adj_symm h),mem_image_of_mem _ (mem_neighbors.mpr h)⟩
  have hset : dir=C∪C.image Prod.swap :=by
    ext p;obtain ⟨a,b⟩:=p
    rw [adje,mem_union]
    constructor
    · intro h
      rcases le_total a b with hle|hle
      · exact Or.inl (by simpa only [edge_of_le hle] using h.2)
      · apply Or.inr
        have hh: (b,a)∈C :=by simpa only [edge_of_le hle] using (adj_symm h).2
        exact mem_image_of_mem Prod.swap hh
    · rintro (h|h)
      · exact graph_mem_adj hc.valid h
      · obtain ⟨⟨x,y⟩,hh,he⟩:=mem_image.mp h
        obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
        exact adj_symm (graph_mem_adj hc.valid hh)
  have dc:Disjoint C (C.image Prod.swap) :=by
    apply disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨p,hp,rfl⟩:=mem_image.mp h₂
    exact (hc.valid _ hp).asymm (hc.valid _ h₁)
  have hdir:dir.card=2*C.card :=by
    rw [hset,card_union_of_disjoint dc,card_image_of_injective _ Prod.swap_injective]
    omega
  omega

theorem cycleCovered_edge_card {n:ℕ} {H:Graph n} (hD:DegTwo H) (hc:CycleCovered H) :
    H.card=∑ C∈cycleAtoms H,(osupp C).card :=by
  classical
  have he : (cycleAtoms H).biUnion id=H :=by
    ext e
    constructor
    · intro h;obtain ⟨C,hC,he⟩:=mem_biUnion.mp h;exact (mem_cycleAtoms.mp hC).1 he
    · intro h;obtain ⟨C,hC,he⟩:=hc e h;exact mem_biUnion.mpr ⟨C,hC,he⟩
  have hd : (↑(cycleAtoms H):Set (Graph n)).PairwiseDisjoint id :=by
    intro C hC D hD' hne
    apply disjoint_left.mpr
    intro e he hf
    have hc' := mem_cycleAtoms.mp hC
    have hd' := mem_cycleAtoms.mp hD'
    exact hne (cycleAtom_eq_of_common_vertex hD hc'.2 hd'.2 hc'.1 hd'.1 e.1
        (osupp_fst he) (osupp_fst hf))
  calc H.card=((cycleAtoms H).biUnion id).card :=congrArg card he.symm
       _ = ∑C∈cycleAtoms H,(id C).card := Finset.card_biUnion hd
       _ = _ := Finset.sum_congr rfl (fun C hC=>cycle_edge_card (mem_cycleAtoms.mp hC).2)

end SSGraphIntersections
#print axioms SSGraphIntersections.cycleCovered_edge_card
