module
public import SSCartesianSupport
public import SSCartesianAdjoin
@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

/-- An embedded nonisolated factor representative supplies an exact product
embedding into the prism; the source graph is not identified by counts. -/
lemma cartesian_prism {m n:ℕ} {G:Graph m} (hg:Valid G)
    {P:GraphRepresentative} (e:Vtx P.1↪Vtx m) (he:Embedded G e (adj P.2))
    (hni:∀ x,∃ y,adj P.2 x y) (f:(Vtx m×Fin 2)↪Vtx n) :
    ∃ d:(Vtx P.1×Vtx singleEdgeRep.1)↪Vtx n, Embedded (prism f G) d (cartAdj P singleEdgeRep) := by
  let d : (Vtx P.1×Fin 2)↪Vtx n := (Function.Embedding.prodMap e (Function.Embedding.refl _)).trans f
  refine ⟨d,?_⟩
  have hsupp (u:Vtx m) : u∈osupp G ↔ ∃a,e a=u := by
    rw [osupp_iff_adj hg]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨a,b,ha,hb,hr⟩:=(he u v).mp hv
      exact ⟨a,ha⟩
    · rintro ⟨a,rfl⟩
      obtain ⟨b,hb⟩:=hni a
      exact ⟨e b,(embedded_adj he a b).mpr hb⟩
  intro u v
  constructor
  · intro h
    obtain ⟨⟨a,i⟩,⟨b,j⟩,rfl,rfl,hrel⟩:=(prism_embedded f G u v).mp h
    rcases hrel with ⟨hg',hij⟩|⟨hab,ha,hij⟩
    · obtain ⟨x,y,hx,hy,hxy⟩:=(he a b).mp hg'
      subst a;subst b
      exact ⟨(x,i),(y,j),rfl,rfl,Or.inl ⟨hxy,hij⟩⟩
    · change a=b at hab
      subst b
      obtain ⟨x,hx⟩:=(hsupp a).mp ha
      subst a
      exact ⟨(x,i),(x,j),rfl,rfl,Or.inr ⟨rfl,(singleEdgeRep_adj i j).mpr hij⟩⟩
  · rintro ⟨⟨x,i⟩,⟨y,j⟩,rfl,rfl,hrel⟩
    apply (embedded_adj (prism_embedded f G) (e x,i) (e y,j)).mpr
    rcases hrel with ⟨hxy,hij⟩|⟨hxy,hij⟩
    · exact Or.inl ⟨(embedded_adj he x y).mpr hxy,hij⟩
    · change x=y at hxy
      subst y
      exact Or.inr ⟨rfl,(hsupp _).mpr ⟨x,rfl⟩,(singleEdgeRep_adj i j).mp hij⟩

lemma cartesian_prism_allowed {m n:ℕ} {G:Graph m} (hg:Valid G)
    (f:(Vtx m×Fin 2)↪Vtx n)
    (h:OfGraphClass (evenCycleClass chosenCycleA chosenCycleCol false∪
      evenCycleClass chosenCycleA chosenCycleCol true) G) :
    CartesianAllowed (insert singleEdgeRep (evenCycleClass chosenCycleA chosenCycleCol false))
      (insert singleEdgeRep (evenCycleClass chosenCycleA chosenCycleCol true)) (prism f G) := by
  obtain ⟨P,hP,e,he⟩:=h
  rcases hP with hp|hp
  · obtain ⟨d,hd⟩:=cartesian_prism hg e he hp.2.1 f
    exact ⟨P,Set.mem_insert_of_mem _ hp,singleEdgeRep,Set.mem_insert _ _,d,hd⟩
  · obtain ⟨d,hd⟩:=cartesian_prism hg e he hp.2.1 f
    apply cartesianAllowed_symm
    exact ⟨P,Set.mem_insert_of_mem _ hp,singleEdgeRep,Set.mem_insert _ _,d,hd⟩

end SSGraphIntersections.UnionCounterexample
