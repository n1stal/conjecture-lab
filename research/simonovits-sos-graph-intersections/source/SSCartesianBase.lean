module
public import SSCycleQuantitative
@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

/-- Adjacency of the literal Cartesian product: change exactly one coordinate
along an edge of that factor. No strong-product diagonals. -/
def cartAdj (P Q : GraphRepresentative) (a b : Vtx P.1 × Vtx Q.1) : Prop :=
  (adj P.2 a.1 b.1 ∧ a.2=b.2) ∨ (a.1=b.1 ∧ adj Q.2 a.2 b.2)

/-- The entire common graph must be isomorphic to the Cartesian product of
one member from each fixed class, up to isolated ambient vertices. -/
def CartesianAllowed (L M:Set GraphRepresentative) {n:ℕ} (H:Graph n) : Prop :=
  ∃ P∈L,∃ Q∈M,∃ f: (Vtx P.1 × Vtx Q.1)↪Vtx n, Embedded H f (cartAdj P Q)

lemma cartesianAllowed_symm {L M:Set GraphRepresentative} {n:ℕ} {H:Graph n}
    (h:CartesianAllowed L M H) : CartesianAllowed M L H := by
  obtain ⟨P,hP,Q,hQ,f,hf⟩:=h
  let e : (Vtx Q.1×Vtx P.1) ↪ Vtx n := (Equiv.prodComm _ _).toEmbedding.trans f
  refine ⟨Q,hQ,P,hP,e,?_⟩
  intro u v
  constructor
  · intro hu
    obtain ⟨⟨a,i⟩,⟨b,j⟩,ha,hb,hrel⟩:=(hf u v).mp hu
    exact ⟨(i,a),(j,b),ha,hb,by
      rcases hrel with ⟨hh,he⟩|⟨he,hh⟩
      · exact Or.inr ⟨he,hh⟩
      · exact Or.inl ⟨hh,he⟩⟩
  · rintro ⟨⟨i,a⟩,⟨j,b⟩,ha,hb,hrel⟩
    apply (hf u v).mpr
    exact ⟨(a,i),(b,j),ha,hb,by
      rcases hrel with ⟨hh,he⟩|⟨he,hh⟩
      · exact Or.inr ⟨he,hh⟩
      · exact Or.inl ⟨hh,he⟩⟩

/-- Realize an abstract finite, loopless symmetric relation by ALL its
actual sorted edges under an embedding. -/
noncomputable def relationGraph {α:Type} [Fintype α] {n:ℕ} (f:α↪Vtx n)
    (R:α→α→Prop) : Graph n :=
  univ.filter (fun e:Edge n=> e.1<e.2 ∧ ∃ a b,f a=e.1 ∧ f b=e.2 ∧ R a b)

lemma relationGraph_valid {α:Type} [Fintype α] {n:ℕ} (f:α↪Vtx n)
    (R:α→α→Prop) : Valid (relationGraph f R) := fun _ h=>(mem_filter.mp h).2.1

lemma relationGraph_embedded {α:Type} [Fintype α] {n:ℕ} (f:α↪Vtx n)
    (R:α→α→Prop) (hs:∀a b,R a b→R b a) (hn:∀a,¬R a a) :
    Embedded (relationGraph f R) f R := by
  intro u v
  constructor
  · intro h
    obtain ⟨_,ht⟩:=mem_filter.mp h.2
    rcases le_total u v with hle|hle
    · simpa only [edge_of_le hle] using ht.2
    · rw [edge_comm,edge_of_le hle] at ht
      obtain ⟨b,a,hb,ha,hr⟩:=ht.2
      exact ⟨a,b,ha,hb,hs _ _ hr⟩
  · rintro ⟨a,b,rfl,rfl,hr⟩
    have hab:f a≠f b := fun he=>hn b (f.injective he ▸ hr)
    refine ⟨hab,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rcases lt_or_gt_of_ne hab with hh|hh
    · rw [edge_of_le hh.le]
      exact ⟨hh,a,b,rfl,rfl,hr⟩
    · rw [edge_comm,edge_of_le hh.le]
      exact ⟨hh,b,a,rfl,rfl,hs _ _ hr⟩

/-- Support-aware prism adjacency; unused ambient positions do not generate
vertical edges. Hence this is Cartesian product on NONISOLATED support. -/
def prismRel {m:ℕ} (G:Graph m) (a b:Vtx m×Fin 2) : Prop :=
  (adj G a.1 b.1 ∧ a.2=b.2) ∨ (a.1=b.1 ∧ a.1∈osupp G ∧ a.2≠b.2)

noncomputable def prism {m n:ℕ} (f:(Vtx m×Fin 2)↪Vtx n) (G:Graph m) : Graph n :=
  relationGraph f (prismRel G)

lemma prism_valid {m n:ℕ} (f:(Vtx m×Fin 2)↪Vtx n) (G:Graph m) : Valid (prism f G) :=
  relationGraph_valid _ _

lemma prism_embedded {m n:ℕ} (f:(Vtx m×Fin 2)↪Vtx n) (G:Graph m) :
    Embedded (prism f G) f (prismRel G) := by
  apply relationGraph_embedded
  · intro a b h
    rcases h with ⟨hr,he⟩|⟨he,hm,hn⟩
    · exact Or.inl ⟨adj_symm hr,he.symm⟩
    · exact Or.inr ⟨he.symm,he ▸ hm,Ne.symm hn⟩
  · intro a h
    rcases h with ⟨hr,_⟩|⟨_,_,hn⟩
    · exact hr.1 rfl
    · exact hn rfl

lemma prism_horizontal {m n:ℕ} (f:(Vtx m×Fin 2)↪Vtx n) (G:Graph m) (x y:Vtx m) :
    adj (prism f G) (f (x,0)) (f (y,0)) ↔ adj G x y := by
  rw [embedded_adj (prism_embedded f G)]
  simp [prismRel]

lemma prism_inj {m n:ℕ} (f:(Vtx m×Fin 2)↪Vtx n) {G H:Graph m}
    (hg:Valid G) (hh:Valid H) (he:prism f G=prism f H) : G=H := by
  apply graph_eq_of_adj hg hh
  intro x y
  rw [←prism_horizontal f G,he,prism_horizontal]

end SSGraphIntersections.UnionCounterexample
