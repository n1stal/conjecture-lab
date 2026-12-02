module
public import SimpleGraphBridge
public import GraphZeroConnectivity
@[expose] public section
namespace DeterminantalKneser
open Set Finset SimpleGraph
noncomputable section
set_option linter.unusedSectionVars false
variable {V Γ:Type*} [Fintype V] [DecidableEq V]
variable [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

theorem endpoint_tree_exact (G:SimpleGraph V)(B:Finset G.edgeSet):
    EndpointSpanningTree (edgeSrc G) (edgeDst G) B ↔
      (edgeGraph (edgeSrc G) (edgeDst G) (B:Set G.edgeSet)).IsTree:=by
  unfold EndpointSpanningTree
  rw [SimpleGraph.isTree_iff_connected_and_card,endpoint_edge_card,Nat.card_eq_fintype_card]
  simp

/-- Full Conjecture 1.2 with literal Mathlib SimpleGraph spanning trees. -/
theorem schrijver_seymour_simple_12 (G:SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (w:G.edgeSet→Γ) (hPC:vertexPConnected G (Fintype.card Γ))
    (hdiv:Fintype.card Γ∣(Fintype.card V-1)):
    ∃ T:SimpleGraph V,T≤G ∧ T.IsTree ∧ ∑ e∈treeMask G T,w e=0:=by
  have hc:vertexPConnected (edgeGraph (edgeSrc G) (edgeDst G) univ) (Fintype.card Γ):=by
    rw [endpoint_univ];exact hPC
  obtain ⟨B,hB,hz⟩:=schrijver_seymour_graph_12 (edgeSrc G) (edgeDst G) w hc hdiv
  let T:=edgeGraph (edgeSrc G) (edgeDst G) (B:Set G.edgeSet)
  refine ⟨T,endpoint_le G _,(endpoint_tree_exact G B).mp hB,?_⟩
  rw [treeMask_endpoint G B]
  exact hz

/-- Full Conjecture 1.3 with literal Mathlib SimpleGraph spanning trees. -/
theorem schrijver_seymour_simple_13 (G:SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (w:G.edgeSet→Γ)
    (hmod:∀ A:Finset G.edgeSet,∃ T:SimpleGraph V,T≤G ∧ T.IsTree ∧ Fintype.card Γ∣(treeMask G T∩A).card):
    ∃ T:SimpleGraph V,T≤G ∧ T.IsTree ∧ ∑ e∈treeMask G T,w e=0:=by
  classical
  have hmod':∀ A:Finset G.edgeSet,∃ B:Finset G.edgeSet,
      EndpointSpanningTree (edgeSrc G) (edgeDst G) B ∧ Fintype.card Γ∣(B∩A).card:=by
    intro A
    obtain ⟨T,hT,hTree,hdiv⟩:=hmod A
    refine ⟨treeMask G T,(endpoint_tree_exact G _).mpr ?_,hdiv⟩
    rw [endpoint_treeMask G T hT]
    exact hTree
  obtain ⟨B,hB,hz⟩:=schrijver_seymour_graph_13 (edgeSrc G) (edgeDst G) w hmod'
  let T:=edgeGraph (edgeSrc G) (edgeDst G) (B:Set G.edgeSet)
  refine ⟨T,endpoint_le G _,(endpoint_tree_exact G B).mp hB,?_⟩
  rw [treeMask_endpoint G B]
  exact hz

/-- Full Conjecture 1.4: if a cyclic weighting avoids zero on all spanning
trees, a binary weighting does too. Literal Mathlib SimpleGraph.IsTree. -/
theorem schrijver_seymour_simple_14 (G:SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet]
    (p:ℕ)(hp:0<p)(w:G.edgeSet→ZMod p)
    (hn:∀T:SimpleGraph V,T≤G→T.IsTree→∑ e∈treeMask G T,w e≠0):
    ∃w':G.edgeSet→ZMod p,(∀e,w' e=0∨w' e=1)∧
      ∀T:SimpleGraph V,T≤G→T.IsTree→∑ e∈treeMask G T,w' e≠0:=by
  classical
  have hn':∀B:Finset G.edgeSet,EndpointSpanningTree (edgeSrc G) (edgeDst G) B→∑ e∈B,w e≠0:=by
    intro B hB
    have h:=hn (edgeGraph (edgeSrc G) (edgeDst G) (B:Set G.edgeSet))
      (endpoint_le G _) ((endpoint_tree_exact G B).mp hB)
    rw [treeMask_endpoint G B] at h
    exact h
  obtain ⟨w',hw',hno⟩:=schrijver_seymour_graph_14 (edgeSrc G) (edgeDst G) p hp w hn'
  refine ⟨w',hw',?_⟩
  intro T hT ht
  apply hno (treeMask G T)
  apply (endpoint_tree_exact G _).mpr
  rw [endpoint_treeMask G T hT]
  exact ht

#print axioms schrijver_seymour_simple_12
#print axioms schrijver_seymour_simple_13
#print axioms schrijver_seymour_simple_14
end
end DeterminantalKneser
