module
public import GraphZeroBasic
public import GraphCut
@[expose] public section
namespace DeterminantalKneser
open Set SimpleGraph Submodule BigOperators Module
noncomputable section
set_option linter.unusedSectionVars false
variable {V E G:Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Schrijver–Seymour Conjecture 1.2 for every finite abelian label group.
    Vertex connectivity is literal connectivity after deletion of any fewer
    than |G| vertices, with at least |G|+1 original vertices. -/
theorem schrijver_seymour_graph_12 (s t:E→V) (w:E→G)
    (hPC:vertexPConnected (edgeGraph s t (univ:Set E)) (Fintype.card G))
    (hdiv:Fintype.card G∣(Fintype.card V-1)) :
    ∃ T:Finset E,EndpointSpanningTree s t T ∧ ∑ e∈T,w e=0 := by
  classical
  have hp : 0<Fintype.card G := Fintype.card_pos
  have hc0 := hPC.2 (∅:Set V) (by simp [hp])
  rw [compl_empty] at hc0
  have hc : (edgeGraph s t (univ:Set E)).Connected := hc0.map (Embedding.induce univ).toHom (by intro v; exact ⟨⟨v,mem_univ _⟩,rfl⟩)
  have hC : MatroidPConnected (graphMatroid s t) (Fintype.card G) := by
    intro A hA hB
    have he : (↑(Aᶜ):Set E)=(A:Set E)ᶜ := by simp
    rw [he] at hB ⊢
    exact graphMatroid_pConnected s t _ hc hPC (A:Set E) hA hB
  have hr := graphMatroid_rank_connected s t hc
  have hd : Fintype.card G∣(graphMatroid s t).eRank.toNat := by
    rwa [show (graphMatroid s t).eRank.toNat=Fintype.card V-1 by omega]
  obtain ⟨B,hB,hz⟩ := zero_base_pconnected (graphMatroid s t) (reducedIncidence s t) w
    (graphMatroid_matrixRepresents s t) (reducedIncidence_span s t) hC hd
  exact ⟨B,(endpoint_base_iff_tree s t hc B).mp hB,hz⟩

#print axioms schrijver_seymour_graph_12
end
end DeterminantalKneser
