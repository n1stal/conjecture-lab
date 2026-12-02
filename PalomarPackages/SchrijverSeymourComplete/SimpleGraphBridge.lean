module
public import GraphMatroid
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
@[expose] public section
namespace DeterminantalKneser
open Set Finset SimpleGraph
noncomputable section
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V]

def edgeSrc (G:SimpleGraph V)(e:G.edgeSet):V:=e.val.out.1
def edgeDst (G:SimpleGraph V)(e:G.edgeSet):V:=e.val.out.2

/-- The endpoint model literally preserves the edge set of an actual
Mathlib simple graph; no orientation convention changes any edge. -/
theorem endpoint_edgeSet (G:SimpleGraph V)(A:Set G.edgeSet):
    (edgeGraph (edgeSrc G) (edgeDst G) A).edgeSet=Subtype.val '' A:=by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · rintro ⟨_,a,ha,h⟩
      refine ⟨a,ha,?_⟩
      have h0:Sym2.mk (edgeSrc G a) (edgeDst G a)=a.val:=Sym2.mk_fst_out_snd_out _
      rw [←h0,Sym2.eq_iff]
      exact h
    · rintro ⟨a,ha,he⟩
      have h0:Sym2.mk (edgeSrc G a) (edgeDst G a)=a.val:=Sym2.mk_fst_out_snd_out _
      have had:G.Adj x y:=(SimpleGraph.mem_edgeSet (G:=G)).mp (he ▸ a.property)
      refine ⟨had.ne,a,ha,?_⟩
      rw [←h0,Sym2.eq_iff] at he
      exact he

theorem endpoint_univ (G:SimpleGraph V):
    edgeGraph (edgeSrc G) (edgeDst G) univ=G:=by
  apply SimpleGraph.edgeSet_injective
  rw [endpoint_edgeSet]
  ext e
  simp only [Set.mem_image,Set.mem_univ,true_and,Subtype.exists]
  exact ⟨fun ⟨x,hx,h⟩=>h ▸ hx,fun h=>⟨e,h,rfl⟩⟩

theorem endpoint_le (G:SimpleGraph V)(A:Set G.edgeSet):
    edgeGraph (edgeSrc G) (edgeDst G) A≤G:=by
  intro x y h
  have he:Sym2.mk x y∈(edgeGraph (edgeSrc G) (edgeDst G) A).edgeSet:=h
  rw [endpoint_edgeSet] at he
  obtain ⟨e,_,he⟩:=he
  exact (SimpleGraph.mem_edgeSet (G:=G)).mp (he ▸ e.property)

theorem endpoint_edge_card (G:SimpleGraph V)(A:Set G.edgeSet):
    Nat.card (edgeGraph (edgeSrc G) (edgeDst G) A).edgeSet=A.ncard:=by
  rw [Nat.card_coe_set_eq,endpoint_edgeSet,Set.ncard_image_of_injective _ Subtype.val_injective]

def treeMask (G T:SimpleGraph V):Finset G.edgeSet:=by
  classical
  let : Fintype G.edgeSet:=Fintype.ofFinite _
  exact univ.filter fun e=>e.val∈T.edgeSet

theorem mem_treeMask (G T:SimpleGraph V)(e:G.edgeSet):
    e∈treeMask G T ↔ e.val∈T.edgeSet:=by
  classical
  simp [treeMask]

theorem endpoint_treeMask (G T:SimpleGraph V)(hT:T≤G):
    edgeGraph (edgeSrc G) (edgeDst G) (treeMask G T:Set G.edgeSet)=T:=by
  apply SimpleGraph.edgeSet_injective
  rw [endpoint_edgeSet]
  ext e
  constructor
  · rintro ⟨e,he,rfl⟩
    exact (mem_treeMask G T e).mp he
  · intro he
    have hm:e∈G.edgeSet:=SimpleGraph.edgeSet_subset_edgeSet.mpr hT he
    exact ⟨⟨e,hm⟩,(mem_treeMask G T _).mpr he,rfl⟩

theorem treeMask_endpoint (G:SimpleGraph V)(B:Finset G.edgeSet):
    treeMask G (edgeGraph (edgeSrc G) (edgeDst G) (B:Set G.edgeSet))=B:=by
  ext e
  rw [mem_treeMask,endpoint_edgeSet]
  constructor
  · rintro ⟨f,hf,he⟩
    exact Subtype.ext he ▸ hf
  · intro he
    exact ⟨e,he,rfl⟩

/-- Literal Mathlib IsTree predicate for spanning subgraphs is equivalent
to the represented cycle-matroid bases. -/
theorem simple_base_iff (G:SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet] (hG:G.Connected)(A:Set G.edgeSet):
    (graphMatroid (edgeSrc G) (edgeDst G)).IsBase A ↔
      (edgeGraph (edgeSrc G) (edgeDst G) A).IsTree:=by
  classical
  rw [graphMatroid_base_iff _ _ (by rwa [endpoint_univ]),SimpleGraph.isTree_iff_connected_and_card,endpoint_edge_card,Nat.card_eq_fintype_card]

/-- The edge count plus component count characterizes finite acyclicity. -/
theorem acyclic_iff_card_components (G:SimpleGraph V):
    G.IsAcyclic ↔ G.edgeSet.ncard+Nat.card G.ConnectedComponent=Nat.card V:=by
  constructor
  · exact SimpleGraph.IsAcyclic.ncard_edgeSet_add_card_connectedComponent
  · intro h
    classical
    have hle:∀c:G.ConnectedComponent,c.supp.ncard≤c.toSimpleGraph.edgeSet.ncard+1:=by
      intro c
      have hh:=c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
      change Nat.card (↑c.supp:Set V)≤Nat.card c.toSimpleGraph.edgeSet+1 at hh
      rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at hh
      exact hh
    have he:∀c:G.ConnectedComponent,c.supp.ncard=c.toSimpleGraph.edgeSet.ncard+1:=by
      intro c
      by_contra hn
      have hh:=Finset.sum_lt_sum (fun d (_:d∈(univ:Finset G.ConnectedComponent))=>hle d)
        ⟨c,mem_univ _,lt_of_le_of_ne (hle c) hn⟩
      rw [SimpleGraph.sum_connectedComponent_ncard_supp,Finset.sum_add_distrib,
        SimpleGraph.sum_connectedComponent_ncard_edgeSet] at hh
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
      have hc:Fintype.card G.ConnectedComponent=Nat.card G.ConnectedComponent:=Nat.card_eq_fintype_card.symm
      rw [hc] at hh
      change Nat.card V < G.edgeSet.ncard+Nat.card G.ConnectedComponent at hh
      rw [h] at hh
      exact (lt_irrefl _) hh
    have ht:∀c:G.ConnectedComponent,c.toSimpleGraph.IsTree:=by
      intro c
      apply SimpleGraph.isTree_iff_connected_and_card.mpr
      refine ⟨c.connected_toSimpleGraph,?_⟩
      change Nat.card c.toSimpleGraph.edgeSet+1=Nat.card (↑c.supp:Set V)
      rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
      exact (he c).symm
    intro v p hp
    let c:=G.connectedComponentMk v
    have hm:∀u∈p.support,u∈c.supp:=by
      intro u hu
      apply (SimpleGraph.ConnectedComponent.mem_supp_iff c u).mpr
      exact SimpleGraph.ConnectedComponent.sound (p.reachable_of_mem_support hu p.start_mem_support)
    exact (ht c).isAcyclic (p.induce c.supp hm)
      (SimpleGraph.Walk.isCycle_induce.mpr hp)

theorem simple_indep_iff (G:SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet] (A:Set G.edgeSet):
    (graphMatroid (edgeSrc G) (edgeDst G)).Indep A ↔
      (edgeGraph (edgeSrc G) (edgeDst G) A).IsAcyclic:=by
  classical
  have he:(edgeGraph (edgeSrc G) (edgeDst G) A).edgeSet.ncard=A.ncard:=by
    rw [←Nat.card_coe_set_eq,endpoint_edge_card]
  rw [graphMatroid_forest,acyclic_iff_card_components,he,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

#print axioms simple_base_iff
#print axioms simple_indep_iff
end
end DeterminantalKneser
