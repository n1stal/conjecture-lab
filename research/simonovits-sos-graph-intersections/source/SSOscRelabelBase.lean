module
public import SSOscBase
@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- Injective placement of a whole simple graph, adding only isolated sites. -/
def oscMapEdge {n m:ℕ} (f : Vtx n ↪ Vtx m) (e : Edge n) : Edge m :=
  edge (f e.1) (f e.2)
def oscMap {n m:ℕ} (f : Vtx n ↪ Vtx m) (G : Graph n) : Graph m :=
  G.image (oscMapEdge f)

lemma oscMap_valid {n m:ℕ} (f : Vtx n ↪ Vtx m) {G : Graph n} (h:Valid G) :
    Valid (oscMap f G) :=by
  rintro _ he
  obtain ⟨p,hp,rfl⟩:=mem_image.mp he
  have hne : f p.1 ≠ f p.2 :=f.injective.ne (h p hp).ne
  rcases lt_or_gt_of_ne hne with hh|hh
  · simpa [oscMapEdge,edge,min_eq_left hh.le,max_eq_right hh.le] using hh
  · simpa [oscMapEdge,edge,min_eq_right hh.le,max_eq_left hh.le] using hh

lemma oscMap_embedded {n m:ℕ} (f : Vtx n ↪ Vtx m) {G:Graph n} (h:Valid G) :
    Embedded (oscMap f G) f (adj G) :=by
  intro u v
  constructor
  · intro huv
    obtain ⟨e,he,hee⟩:=mem_image.mp huv.2
    rcases edge_eq_iff.mp hee with ha|ha
    · exact ⟨_,_,ha.1,ha.2,graph_mem_adj h he⟩
    · exact ⟨_,_,ha.2,ha.1,adj_symm (graph_mem_adj h he)⟩
  · rintro ⟨a,b,rfl,rfl,hab⟩
    refine ⟨f.injective.ne hab.1,?_⟩
    obtain hlt|hgt := lt_or_gt_of_ne hab.1
    · apply mem_image.mpr
      refine ⟨edge a b,hab.2,?_⟩
      rw [edge_of_le hlt.le];rfl
    · apply mem_image.mpr
      refine ⟨edge a b,hab.2,?_⟩
      rw [edge_comm a b,edge_of_le hgt.le];exact edge_comm _ _

lemma oscMapEdge_injOn {n m:ℕ} (f : Vtx n ↪ Vtx m) {G : Graph n} (h:Valid G) :
    Set.InjOn (oscMapEdge f) ↑G :=by
  intro a ha b hb he
  rcases edge_eq_iff.mp he with hh|hh
  · exact Prod.ext (f.injective hh.1) (f.injective hh.2)
  · obtain h₁:=f.injective hh.1
    obtain h₂:=f.injective hh.2
    have h₃:=h a ha
    have h₄:=h b hb
    exact ((not_lt_of_ge (by simpa only [h₁,h₂] using h₄.le)) h₃).elim

lemma oscMap_card {n m:ℕ} (f : Vtx n ↪ Vtx m) {G : Graph n} (h:Valid G) :
    (oscMap f G).card=G.card :=Finset.card_image_of_injOn (oscMapEdge_injOn f h)

lemma osupp_iff_adj {n:ℕ} {G:Graph n} (h:Valid G) (u:Vtx n) :
    u∈osupp G ↔ ∃v,adj G u v :=by
  constructor
  · intro hu
    rcases mem_union.mp hu with hh|hh
    · obtain ⟨e,he,rfl⟩:=mem_image.mp hh;exact ⟨_,graph_mem_adj h he⟩
    · obtain ⟨e,he,rfl⟩:=mem_image.mp hh;exact ⟨_,adj_symm (graph_mem_adj h he)⟩
  · rintro ⟨v,hv⟩
    rcases le_total u v with huv|hvu
    · have hh:=hv.2;rw [edge_of_le huv] at hh;exact osupp_fst hh
    · have hh:=(adj_symm hv).2;rw [edge_of_le hvu] at hh;exact osupp_snd hh

lemma oscMap_osupp {n m:ℕ} (f : Vtx n ↪ Vtx m) {G:Graph n} (h:Valid G) :
    osupp (oscMap f G)=(osupp G).image f :=by
  ext u
  rw [osupp_iff_adj (oscMap_valid f h)]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨a,b,ha,hb,hab⟩:=(oscMap_embedded f h u v).mp hv
    exact mem_image.mpr ⟨a,(osupp_iff_adj h a).mpr ⟨b,hab⟩,ha⟩
  · intro hu
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hu
    obtain ⟨b,hab⟩:=(osupp_iff_adj h a).mp ha
    exact ⟨f b,(embedded_adj (oscMap_embedded f h) _ _).mpr hab⟩

lemma oscMap_oball {n m:ℕ} (f : Vtx n ↪ Vtx m) {G:Graph n} (h:Valid G)
    (a:Vtx n) (r:ℕ) : oball (oscMap f G) (f a) r=(oball G a r).image f :=by
  induction r with
  | zero => simp [oball]
  | succ r ih =>
    ext v
    simp only [oball,ih,mem_union,mem_biUnion,mem_image]
    constructor
    · rintro (h₀|h₁)
      · obtain ⟨v,hv,rfl⟩:=h₀;exact ⟨v,Or.inl hv,rfl⟩
      · obtain ⟨_,⟨b,hb,rfl⟩,hc⟩:=h₁
        obtain ⟨u,w,hu,hw,huw⟩:=(oscMap_embedded f h _ _).mp (mem_neighbors.mp hc)
        have hh:=f.injective hu;subst u
        exact ⟨w,Or.inr ⟨b,hb,mem_neighbors.mpr huw⟩,hw⟩
    · rintro ⟨u,(h₀|h₁),rfl⟩
      · exact Or.inl ⟨u,h₀,rfl⟩
      · obtain ⟨b,hb,hbu⟩:=h₁
        exact Or.inr ⟨f b,⟨b,hb,rfl⟩,mem_neighbors.mpr
          ((embedded_adj (oscMap_embedded f h) _ _).mpr (mem_neighbors.mp hbu))⟩

lemma oscMap_pull_subset {n m:ℕ} (f:Vtx n ↪ Vtx m) {G:Graph n} {J:Graph m}
    (hj:J⊆oscMap f G) : ∃ I:Graph n,I⊆G ∧ oscMap f I=J :=by
  classical
  let I:=G.filter fun e=>oscMapEdge f e∈J
  refine ⟨I,filter_subset _ _,?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨a,ha,rfl⟩:=mem_image.mp he
    exact (mem_filter.mp ha).2
  · intro he
    obtain ⟨a,ha,rfl⟩:=mem_image.mp (hj he)
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,he⟩,rfl⟩
end SSGraphIntersections
