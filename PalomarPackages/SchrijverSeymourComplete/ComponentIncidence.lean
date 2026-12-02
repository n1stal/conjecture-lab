module
public import GraphIncidence
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Paths
@[expose] public section
namespace DeterminantalKneser
open Set SimpleGraph
noncomputable section
set_option linter.unusedSectionVars false
variable {V E:Type*} [Fintype V] [DecidableEq V]

abbrev PartVertex (s t:E→V) (A:Set E) :=
  (edgeGraph s t A).ConnectedComponent ⊕ (edgeGraph s t Aᶜ).ConnectedComponent

def leftComp (s t:E→V) (A:Set E) (v:V) : PartVertex s t A :=
  Sum.inl ((edgeGraph s t A).connectedComponentMk v)
def rightComp (s t:E→V) (A:Set E) (v:V) : PartVertex s t A :=
  Sum.inr ((edgeGraph s t Aᶜ).connectedComponentMk v)

def componentGraph (s t:E→V) (A:Set E) : SimpleGraph (PartVertex s t A) :=
  edgeGraph (leftComp s t A) (rightComp s t A) univ

lemma left_right_adj (s t:E→V) (A:Set E) (v:V) :
    (componentGraph s t A).Adj (leftComp s t A v) (rightComp s t A v) :=
  ⟨by simp [leftComp,rightComp],v,mem_univ _,Or.inl ⟨rfl,rfl⟩⟩

lemma same_component_of_edge (s t:E→V) (A:Set E) {u v:V}
    (h:(edgeGraph s t (univ:Set E)).Adj u v) :
    leftComp s t A u=leftComp s t A v ∨ rightComp s t A u=rightComp s t A v := by
  obtain ⟨_,e,_,he⟩:=h
  by_cases hA:e∈A
  · left
    have hc:=comp_same_edge s t A e hA
    rcases he with ⟨hs,ht⟩|⟨hs,ht⟩
    · rw [hs,ht] at hc
      exact congrArg Sum.inl hc
    · rw [hs,ht] at hc
      exact congrArg Sum.inl hc.symm
  · right
    have hc:=comp_same_edge s t Aᶜ e hA
    rcases he with ⟨hs,ht⟩|⟨hs,ht⟩
    · rw [hs,ht] at hc
      exact congrArg Sum.inr hc
    · rw [hs,ht] at hc
      exact congrArg Sum.inr hc.symm

lemma left_reachable_of_adj (s t:E→V) (A:Set E) {u v:V}
    (h:(edgeGraph s t (univ:Set E)).Adj u v) :
    (componentGraph s t A).Reachable (leftComp s t A u) (leftComp s t A v) := by
  rcases same_component_of_edge s t A h with h|h
  · rw [h]
  · have hu: (componentGraph s t A).Reachable (leftComp s t A u) (rightComp s t A u):=
      (left_right_adj s t A u).reachable
    have hv: (componentGraph s t A).Reachable (rightComp s t A v) (leftComp s t A v):=
      (left_right_adj s t A v).reachable.symm
    rw [h] at hu
    exact hu.trans hv

lemma left_reachable_of_reachable (s t:E→V) (A:Set E) {u v:V}
    (h:(edgeGraph s t (univ:Set E)).Reachable u v) :
    (componentGraph s t A).Reachable (leftComp s t A u) (leftComp s t A v) := by
  obtain ⟨p⟩:=h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h p ih => exact (left_reachable_of_adj s t A h).trans ih

lemma componentGraph_connected (s t:E→V) (A:Set E)
    (hG:(edgeGraph s t (univ:Set E)).Connected) : (componentGraph s t A).Connected := by
  have hn:Nonempty V:=hG.nonempty
  constructor
  · intro x y
    have hx:∃ u:V,(componentGraph s t A).Reachable x (leftComp s t A u) := by
      rcases x with a|b
      · obtain ⟨u,hu⟩:=comp_exists _ a
        refine ⟨u,?_⟩
        rw [leftComp,hu]
      · obtain ⟨u,hu⟩:=comp_exists _ b
        refine ⟨u,?_⟩
        have h: rightComp s t A u=Sum.inr b:=congrArg Sum.inr hu
        rw [←h]
        exact (left_right_adj s t A u).reachable.symm
    have hy:∃ v:V,(componentGraph s t A).Reachable y (leftComp s t A v) := by
      rcases y with a|b
      · obtain ⟨v,hv⟩:=comp_exists _ a
        refine ⟨v,?_⟩
        rw [leftComp,hv]
      · obtain ⟨v,hv⟩:=comp_exists _ b
        refine ⟨v,?_⟩
        have h: rightComp s t A v=Sum.inr b:=congrArg Sum.inr hv
        rw [←h]
        exact (left_right_adj s t A v).reachable.symm
    obtain ⟨u,hu⟩:=hx; obtain ⟨v,hv⟩:=hy
    exact hu.trans ((left_reachable_of_reachable s t A (hG.preconnected u v)).trans hv.symm)


lemma componentGraph_no_left (s t:E→V) (A:Set E) (x y:(edgeGraph s t A).ConnectedComponent) :
    ¬(componentGraph s t A).Adj (Sum.inl x) (Sum.inl y) := by
  rintro ⟨_,v,_,h⟩
  rcases h with ⟨_,h⟩|⟨_,h⟩ <;> simp [rightComp] at h

lemma componentGraph_no_right (s t:E→V) (A:Set E) (x y:(edgeGraph s t Aᶜ).ConnectedComponent) :
    ¬(componentGraph s t A).Adj (Sum.inr x) (Sum.inr y) := by
  rintro ⟨_,v,_,h⟩
  rcases h with ⟨h,_⟩|⟨h,_⟩ <;> simp [leftComp] at h

lemma two_step_of_nonadj {W:Type*} (T:SimpleGraph W) (hT:T.Connected) {x y:W}
    (hne:x≠y) (hna:¬T.Adj x y) : ∃u v:W,T.Adj x u ∧ T.Adj u v ∧ x≠v := by
  obtain ⟨p,hp⟩:=hT.exists_isPath x y
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ u _ hu q =>
    cases q with
    | nil => exact (hna hu).elim
    | @cons _ v _ hv q =>
      refine ⟨u,v,hu,hv,?_⟩
      have hd:=hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons,List.nodup_cons,List.mem_cons,not_or] at hd
      intro he
      exact hd.1.2 (he.symm ▸ q.start_mem_support)

lemma bipartite_internal_edge {X Y:Type*} (T:SimpleGraph (X⊕Y))
    (hT:T.Connected) (hX:∃x x':X,x≠x') (hY:∃y y':Y,y≠y')
    (hLL:∀x x':X,¬T.Adj (Sum.inl x) (Sum.inl x'))
    (hRR:∀y y':Y,¬T.Adj (Sum.inr y) (Sum.inr y')) :
    ∃r a u v:X⊕Y,T.Adj r a ∧ T.Adj r u ∧ T.Adj a v ∧ u≠a ∧ v≠r := by
  obtain ⟨x,x',hx⟩:=hX
  obtain ⟨u,v,hu,hv,hne⟩:=two_step_of_nonadj T hT (show Sum.inl x≠Sum.inl x' from fun h=>hx (Sum.inl.inj h)) (hLL x x')
  rcases u with q|r
  · exact (hLL x q hu).elim
  · obtain ⟨y,y',hy⟩:=hY
    have hr:∃r':Y,r≠r':=by
      by_cases h:r=y
      · exact ⟨y',h.trans_ne hy⟩
      · exact ⟨y,h⟩
    obtain ⟨r',hr'⟩:=hr
    obtain ⟨a,b,ha,hb,hab⟩:=two_step_of_nonadj T hT
      (show Sum.inr r≠Sum.inr r' from fun h=>hr' (Sum.inr.inj h)) (hRR r r')
    by_cases he:a=Sum.inl x
    · refine ⟨Sum.inr r,a,v,b,ha,hv, hb,?_,hab.symm⟩
      rwa [he,ne_comm]
    · exact ⟨Sum.inr r,a,Sum.inl x,b,ha,hu.symm,hb,Ne.symm he,hab.symm⟩

#print axioms componentGraph_connected
#print axioms bipartite_internal_edge
end
end DeterminantalKneser
