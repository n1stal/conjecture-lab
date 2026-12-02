module
public import GraphMatroid
public import ZeroCocircuit
@[expose] public section
namespace DeterminantalKneser
open Set Submodule BigOperators Module
noncomputable section
set_option linter.unusedSectionVars false
variable {V E G:Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Spanning tree in the endpoint graph, with actual labelled edges retained.
    Equivalently a connected spanning forest; the edge cardinality criterion
    prohibits cycles, loops and redundant parallel edges. -/
def EndpointSpanningTree (s t:E→V) (T:Finset E) : Prop :=
  (edgeGraph s t (T:Set E)).Connected ∧ T.card+1=Fintype.card V

theorem endpoint_base_iff_tree (s t:E→V) (hc:(edgeGraph s t (univ:Set E)).Connected) (T:Finset E) :
    (graphMatroid s t).IsBase (T:Set E)↔EndpointSpanningTree s t T := by
  rw [graphMatroid_base_iff s t hc]; simp [EndpointSpanningTree]

theorem connected_of_tree (s t:E→V) {T:Finset E} (hT:EndpointSpanningTree s t T) :
    (edgeGraph s t (univ:Set E)).Connected := by
  apply hT.1.mono
  intro x y h
  obtain ⟨hne,e,he,hr⟩ := h
  exact ⟨hne,e,mem_univ _,hr⟩

/-- Schrijver–Seymour Conjecture 1.3, all finite labelled undirected graphs
    (even parallel edges and loops), every finite abelian label group. -/
theorem schrijver_seymour_graph_13 (s t:E→V) (w:E→G)
    (hmod:∀ A:Finset E,∃ T:Finset E,EndpointSpanningTree s t T ∧ Fintype.card G∣(T∩A).card) :
    ∃ T:Finset E,EndpointSpanningTree s t T ∧ ∑ e∈T,w e=0 := by
  obtain ⟨T,hT,_⟩ := hmod ∅
  have hc := connected_of_tree s t hT
  obtain ⟨B,hB,hz⟩ := zero_base (graphMatroid s t) (reducedIncidence s t) w
    (graphMatroid_matrixRepresents s t) (reducedIncidence_span s t) (by
      intro A
      obtain ⟨T,hT,hdiv⟩ := hmod A
      exact ⟨T,(endpoint_base_iff_tree s t hc T).mpr hT,hdiv⟩)
  exact ⟨B,(endpoint_base_iff_tree s t hc B).mp hB,hz⟩

/-- Schrijver–Seymour Conjecture 1.4, every positive cyclic order. -/
theorem schrijver_seymour_graph_14 (s t:E→V) (p:ℕ) (hp:0<p) (w:E→ZMod p)
    (hn:∀ T:Finset E,EndpointSpanningTree s t T→∑ e∈T,w e≠0) :
    ∃ w':E→ZMod p,(∀ e,w' e=0∨w' e=1) ∧
      ∀ T:Finset E,EndpointSpanningTree s t T→∑ e∈T,w' e≠0 := by
  classical
  by_cases hc:(edgeGraph s t (univ:Set E)).Connected
  · obtain ⟨w',hw',hno⟩ := zero_base_binary_obstruction (graphMatroid s t) (reducedIncidence s t)
      (graphMatroid_matrixRepresents s t) (reducedIncidence_span s t) p hp w (by
        intro B hB; exact hn B ((endpoint_base_iff_tree s t hc B).mp hB))
    exact ⟨w',hw',fun T hT=>hno T ((endpoint_base_iff_tree s t hc T).mpr hT)⟩
  · exact ⟨fun _=>0,fun _=>Or.inl rfl,fun T hT=>(hc (connected_of_tree s t hT)).elim⟩

#print axioms schrijver_seymour_graph_13
#print axioms schrijver_seymour_graph_14
end
end DeterminantalKneser
