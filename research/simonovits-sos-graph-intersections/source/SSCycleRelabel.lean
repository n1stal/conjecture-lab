module
public import SSCycleAtoms
@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

lemma oscMap_cycle_iff {n m:ℕ} (f:Vtx n ↪ Vtx m) {G:Graph n} (h:Valid G) :
    OCycle (oscMap f G) ↔ OCycle G :=by
  constructor
  · intro p
    have hs:=oscMap_osupp f h
    refine ⟨h,?_,?_,?_⟩
    · obtain ⟨e,he⟩:=p.nonempty
      obtain ⟨a,ha,_⟩:=mem_image.mp he; exact ⟨a,ha⟩
    · intro v hv
      rw [←oscMap_deg f h]
      exact p.regular _ (by rw [hs];exact mem_image_of_mem _ hv)
    · intro a ha b hb
      obtain ⟨r,hr⟩:=p.connected (f a) (by rw [hs];exact mem_image_of_mem _ ha)
        (f b) (by rw [hs];exact mem_image_of_mem _ hb)
      rw [oscMap_oball f h] at hr
      obtain ⟨v,hv,he⟩:=mem_image.mp hr
      exact ⟨r,(f.injective he) ▸ hv⟩
  · intro p
    refine ⟨oscMap_valid f h,?_,?_,?_⟩
    · obtain ⟨e,he⟩:=p.nonempty
      exact ⟨_,mem_image_of_mem _ he⟩
    · intro v hv
      rw [oscMap_osupp f h] at hv
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hv
      rw [oscMap_deg f h];exact p.regular _ ha
    · intro v hv w hw
      rw [oscMap_osupp f h] at hv hw
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hv
      obtain ⟨b,hb,rfl⟩:=mem_image.mp hw
      obtain ⟨r,hr⟩:=p.connected _ ha _ hb
      exact ⟨r,by rw [oscMap_oball f h];exact mem_image_of_mem _ hr⟩


theorem oscMap_eq_of_embedded {n m:ℕ} {P:Graph n} {G:Graph m} (f:Vtx n ↪ Vtx m)
    (hp:Valid P) (hg:Valid G) (h:Embedded G f (adj P)) : oscMap f P=G :=by
  apply graph_eq_of_adj (oscMap_valid f hp) hg
  intro a b
  exact (oscMap_embedded f hp a b).trans (h a b).symm

lemma oscMap_degTwo_iff {n m:ℕ} {P:Graph n} (f:Vtx n ↪ Vtx m) (hp:Valid P) :
    DegTwo (oscMap f P) ↔ DegTwo P :=by
  refine ⟨fun h v=>?_,fun h=>embedded_deg_bound (oscMap_embedded f hp) h⟩
  rw [←oscMap_deg f hp]
  exact h _

theorem cycleAtoms_oscMap {n m:ℕ} {P:Graph n} (f:Vtx n ↪ Vtx m) (hp:Valid P) :
    cycleAtoms (oscMap f P)=(cycleAtoms P).image (oscMap f) :=by
  ext X
  constructor
  · intro hx
    obtain ⟨hs,hc⟩:=mem_cycleAtoms.mp hx
    obtain ⟨I,hi,rfl⟩:=oscMap_pull_subset f hs
    have hiv:Valid I:=fun e he=>hp e (hi he)
    exact mem_image.mpr ⟨I,mem_cycleAtoms.mpr ⟨hi,(oscMap_cycle_iff f hiv).mp hc⟩,rfl⟩
  · intro hx
    obtain ⟨I,hi,rfl⟩:=mem_image.mp hx
    obtain ⟨hs,hc⟩:=mem_cycleAtoms.mp hi
    exact mem_cycleAtoms.mpr ⟨image_subset_image hs,(oscMap_cycle_iff f hc.valid).mpr hc⟩

theorem cycleAtomsAt_oscMap {n m:ℕ} {P:Graph n} (f:Vtx n ↪ Vtx m) (hp:Valid P) (k:ℕ) :
    cycleAtomsAt (oscMap f P) k=(cycleAtomsAt P k).image (oscMap f) :=by
  ext X
  constructor
  · intro hx
    obtain ⟨hs,hc,hk⟩:=mem_cycleAtomsAt.mp hx
    obtain ⟨I,hi,rfl⟩:=oscMap_pull_subset f hs
    have hiv:Valid I:=fun e he=>hp e (hi he)
    exact mem_image.mpr ⟨I,mem_cycleAtomsAt.mpr ⟨hi,(oscMap_cycle_iff f hiv).mp hc,
      (oscMap_card_supp f hiv).symm.trans hk⟩,rfl⟩
  · intro hx
    obtain ⟨I,hi,rfl⟩:=mem_image.mp hx
    obtain ⟨hs,hc,hk⟩:=mem_cycleAtomsAt.mp hi
    exact mem_cycleAtomsAt.mpr ⟨image_subset_image hs,(oscMap_cycle_iff f hc.valid).mpr hc,
      (oscMap_card_supp f hc.valid).trans hk⟩

theorem oscMap_cycleAtomsAt_card {n m:ℕ} {P:Graph n} (f:Vtx n ↪ Vtx m) (hp:Valid P) (k:ℕ) :
    (cycleAtomsAt (oscMap f P) k).card=(cycleAtomsAt P k).card :=by
  rw [cycleAtomsAt_oscMap f hp,card_image_of_injOn]
  intro C hC D hD he
  exact (oscMap_eq_iff f (mem_cycleAtomsAt.mp hC).2.1.valid
    (mem_cycleAtomsAt.mp hD).2.1.valid).mp he

theorem oscMap_cycleCovered_iff {n m:ℕ} {P:Graph n} (f:Vtx n ↪ Vtx m) (hp:Valid P) :
    CycleCovered (oscMap f P) ↔ CycleCovered P :=by
  constructor
  · intro h e he
    obtain ⟨X,hx,hmem⟩:=h _ (mem_image_of_mem (oscMapEdge f) he)
    rw [cycleAtoms_oscMap f hp] at hx
    obtain ⟨I,hi,rfl⟩:=mem_image.mp hx
    obtain ⟨j,hj,hej⟩:=mem_image.mp hmem
    have hsub:=(mem_cycleAtoms.mp hi).1
    have hje:=oscMapEdge_injOn f hp (hsub hj) he hej
    exact ⟨I,hi,hje ▸ hj⟩
  · intro h e he
    obtain ⟨j,hj,rfl⟩:=mem_image.mp he
    obtain ⟨I,hi,heI⟩:=h _ hj
    exact ⟨_,(cycleAtoms_oscMap f hp).symm ▸ mem_image_of_mem (oscMap f) hi,
      mem_image_of_mem (oscMapEdge f) heI⟩
end SSGraphIntersections
#print axioms SSGraphIntersections.oscMap_cycleCovered_iff
