module
public import SSCycleRelabel
public import SSCycleShapeBase
public import SSUnionGraphClass

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

lemma cycleShape_map_iff {s n m:ℕ} {ell:Fin s→ℕ} {T:Finset (Fin s)}
    {P:Graph n} (f:Vtx n↪Vtx m) (hp:Valid P) :
    CycleShape ell T (oscMap f P) ↔ CycleShape ell T P := by
  constructor
  · intro h
    refine ⟨hp,(oscMap_degTwo_iff f hp).mp h.2.1,(oscMap_cycleCovered_iff f hp).mp h.2.2.1,?_,?_⟩
    · intro j
      rw [←oscMap_cycleAtomsAt_card f hp]
      exact h.2.2.2.1 j
    · intro C hC
      have hc:oscMap f C∈cycleAtoms (oscMap f P) := by
        rw [cycleAtoms_oscMap f hp]
        exact mem_image_of_mem _ hC
      obtain ⟨j,hj⟩:=h.2.2.2.2 _ hc
      rw [oscMap_card_supp f (mem_cycleAtoms.mp hC).2.valid] at hj
      exact ⟨j,hj⟩
  · intro h
    refine ⟨oscMap_valid f hp,(oscMap_degTwo_iff f hp).mpr h.2.1,
      (oscMap_cycleCovered_iff f hp).mpr h.2.2.1,?_,?_⟩
    · intro j
      rw [oscMap_cycleAtomsAt_card f hp]
      exact h.2.2.2.1 j
    · intro C hC
      rw [cycleAtoms_oscMap f hp] at hC
      obtain ⟨D,hD,rfl⟩:=mem_image.mp hC
      obtain ⟨j,hj⟩:=h.2.2.2.2 D hD
      exact ⟨j,(oscMap_card_supp f (mem_cycleAtoms.mp hD).2.valid).trans hj⟩

/-- Every actual simple graph has an actual representative on exactly
its nonisolated vertices, preserving the complete edge set. -/
lemma support_representative {n:ℕ} (G:Graph n) (hg:Valid G) :
    ∃ k:ℕ, ∃ P:Graph k, ∃ f:Vtx k↪Vtx n,Valid P∧(∀v,∃w,adj P v w)∧oscMap f P=G := by
  classical
  let S:=osupp G
  let f : Vtx S.card↪Vtx n := S.equivFin.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hfrange (v:Vtx n) (hv:v∈S) : ∃ a:Vtx S.card,f a=v := by
    refine ⟨S.equivFin ⟨v,hv⟩,?_⟩
    change (S.equivFin.symm (S.equivFin ⟨v,hv⟩)).val=v
    rw [Equiv.symm_apply_apply]
  have hfin (a:Vtx S.card) : f a∈S := (S.equivFin.symm a).property
  let K:Graph S.card:=univ.filter fun e=>e.1<e.2
  have hk:Valid K := fun _ he=>(mem_filter.mp he).2
  have hsub : G⊆oscMap f K := by
    intro e he
    obtain ⟨a,ha⟩:=hfrange e.1 (osupp_fst he)
    obtain ⟨b,hb⟩:=hfrange e.2 (osupp_snd he)
    have hne:a≠b := by intro hh;apply (hg e he).ne;rw [←ha,←hb,hh]
    have hK:edge a b∈K := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases lt_or_gt_of_ne hne with h|h
      · rw [edge_of_le h.le];exact h
      · rw [edge_comm,edge_of_le h.le];exact h
    apply mem_image.mpr
    refine ⟨edge a b,hK,?_⟩
    unfold oscMapEdge
    rcases le_total a b with hab|hab
    · rw [edge_of_le hab]
      change edge (f a) (f b)=e
      rw [ha,hb,edge_of_le (hg e he).le]
    · rw [edge_comm a b,edge_of_le hab]
      change edge (f b) (f a)=e
      rw [hb,ha,edge_comm,edge_of_le (hg e he).le]
  obtain ⟨P,hPK,hmap⟩:=oscMap_pull_subset f hsub
  have hp:Valid P := fun e he=>hk e (hPK he)
  have hEmb : Embedded G f (adj P) := by rw [←hmap];exact oscMap_embedded f hp
  refine ⟨S.card,P,f,hp,?_,hmap⟩
  intro a
  obtain ⟨v,hv⟩:=(osupp_iff_adj hg (f a)).mp (hfin a)
  obtain ⟨b,c,hb,hc,hr⟩:=(hEmb _ _).mp hv
  have he:=f.injective hb
  subst b
  exact ⟨c,hr⟩

/-- The stronger two fixed classes are sets of actual finite graphs
without isolated vertices; isomorphism membership is exact. -/
def evenCycleClass (A:∀q,Fin (cycleN q)→Finset (Fin (cycleSlots q)))
    (col:∀q,Edge (cycleN q)→Bool) (b:Bool) : Set GraphRepresentative :=
  {P | Valid P.2 ∧ (∀v,∃w,adj P.2 v w) ∧ CycleAllowed A col b P.2}

lemma ofEvenCycleClass_iff {A:∀q,Fin (cycleN q)→Finset (Fin (cycleSlots q))}
    {col:∀q,Edge (cycleN q)→Bool} {b:Bool} {n:ℕ} {G:Graph n} (hg:Valid G) :
    OfGraphClass (evenCycleClass A col b) G ↔ CycleAllowed A col b G := by
  constructor
  · rintro ⟨P,hP,f,hEmb⟩
    obtain ⟨hp,hni,q,i,j,hij,hcol,hs⟩:=hP
    have hm:=oscMap_eq_of_embedded f hp hg hEmb
    have hshape:CycleShape (cycleLen q) (label (A q) i j) G := by
      rw [←hm]
      exact (cycleShape_map_iff f hp).mpr hs
    exact ⟨q,i,j,hij,hcol,hshape⟩
  · rintro ⟨q,i,j,hij,hcol,hs⟩
    obtain ⟨k,P,f,hp,hni,hmap⟩:=support_representative G hg
    have hshape:CycleShape (cycleLen q) (label (A q) i j) P := by
      apply (cycleShape_map_iff f hp).mp
      rwa [hmap]
    have hP : (⟨k,P⟩:GraphRepresentative)∈evenCycleClass A col b :=
      ⟨hp,hni,q,i,j,hij,hcol,hshape⟩
    refine ⟨⟨k,P⟩,hP,f,?_⟩
    rw [←hmap]
    exact oscMap_embedded f hp

/-- Every representative is an actual disjoint union of even cycles:
all vertices have degree two, every edge lies in a connected cycle,
and each cycle component has even support size. -/
def EvenCycleRepresentatives (L:Set GraphRepresentative) : Prop :=
  ∀P∈L,Valid P.2 ∧ (∀v,deg P.2 v=2) ∧ CycleCovered P.2 ∧
    ∀C∈cycleAtoms P.2,Even (osupp C).card

lemma evenCycleClass_representatives (A:∀q,Fin (cycleN q)→Finset (Fin (cycleSlots q)))
    (col:∀q,Edge (cycleN q)→Bool) (b:Bool) : EvenCycleRepresentatives (evenCycleClass A col b) := by
  intro P hP
  obtain ⟨hp,hni,q,i,j,hij,hcol,hs⟩:=hP
  refine ⟨hp,?_,hs.2.2.1,?_⟩
  · intro v
    obtain ⟨w,hw⟩:=hni v
    obtain ⟨C,hC,he⟩:=hs.2.2.1 _ hw.2
    obtain ⟨hsub,hcyc⟩:=mem_cycleAtoms.mp hC
    have hv : v∈osupp C := osupp_of_adj (adj_symm (show adj C v w from ⟨hw.1,he⟩))
    have hn:=cycleAtom_has_all_neighbors hs.2.1 hcyc hsub hv
    have hh:=hcyc.regular v hv
    unfold deg at hh ⊢
    rw [←hn]
    exact hh
  · intro C hC
    obtain ⟨j,hj⟩:=hs.2.2.2.2 C hC
    rw [hj]
    exact cycleLen_even q j

end SSGraphIntersections.UnionCounterexample
