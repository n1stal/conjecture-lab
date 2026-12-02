module
public import ComponentIncidence
public import GraphMatroid
@[expose] public section
namespace DeterminantalKneser
open Set SimpleGraph
noncomputable section
set_option linter.unusedSectionVars false
instance {U:Type*} (H:SimpleGraph U) : DecidableEq H.ConnectedComponent := Classical.decEq _

variable {V E:Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def edgeKey {W J:Type*} (f g:J→W) (j:J) : Sym2 W := s(f j,g j)

lemma key_eq {W J:Type*} (f g:J→W) (i j:J) :
    edgeKey f g i=edgeKey f g j ↔
      (f i=f j ∧ g i=g j)∨(f i=g j ∧ g i=f j) :=
  Sym2.eq.trans Sym2.rel_iff

lemma key_of_adj {W J:Type*} (f g:J→W) (B:Set J) {r a:W}
    (h:(edgeGraph f g B).Adj r a) :
    ∃j∈B,edgeKey f g j=s(r,a) ∧ (f j=r ∨ g j=r) ∧ (f j=a ∨ g j=a) := by
  obtain ⟨_,j,hj,hh⟩:=h
  refine ⟨j,hj,?_,?_,?_⟩
  · exact Sym2.eq.mpr (Sym2.rel_iff.mpr hh)
  · exact hh.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.2)
  · exact hh.elim (fun h=>Or.inr h.2) (fun h=>Or.inl h.1)

lemma key_edgeSet {W J:Type*} (f g:J→W) (B:Set J)
    (hneq:∀ j,f j≠g j) : (edgeGraph f g B).edgeSet = edgeKey f g '' B := by
  ext e
  induction e using Sym2.inductionOn with
  | _ r a =>
    rw [SimpleGraph.mem_edgeSet]
    constructor
    · intro h
      obtain ⟨j,hj,hk,_,_⟩:=key_of_adj f g B h
      exact ⟨j,hj,hk⟩
    · rintro ⟨j,hj,hk⟩
      have hh:=Sym2.rel_iff.mp (Sym2.eq.mp hk)
      refine ⟨?_,j,hj,hh⟩
      rcases hh with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [←h1,←h2]
        exact hneq j
      · rw [←h1,←h2]
        exact (hneq j).symm

lemma comp_keys_injOn (s t:E→V) (A:Set E) (B:Set V)
    (hB:LinearIndepOn ℚ (incidenceVec (leftComp s t A) (rightComp s t A)) B) :
    Set.InjOn (edgeKey (leftComp s t A) (rightComp s t A)) B := by
  intro i hi j hj h
  rcases (key_eq _ _ _ _).mp h with ⟨hl,hr⟩|⟨hl,hr⟩
  · have hh:incidenceVec (leftComp s t A) (rightComp s t A) i=
      incidenceVec (leftComp s t A) (rightComp s t A) j:=by unfold incidenceVec;rw [hl,hr]
    have he : (⟨i,hi⟩:B)=(⟨j,hj⟩:B) := hB.linearIndependent_restrict.injective hh
    exact congrArg Subtype.val he
  · simp [leftComp,rightComp] at hl

lemma component_internal_tree (s t:E→V) (A:Set E)
    (hG:(edgeGraph s t (univ:Set E)).Connected)
    (_hA:2≤Fintype.card (edgeGraph s t A).ConnectedComponent)
    (_hC:2≤Fintype.card (edgeGraph s t Aᶜ).ConnectedComponent) :
    ∃B:Set V, B.ncard+1=Fintype.card (PartVertex s t A) ∧
      LinearIndepOn ℚ (incidenceVec (leftComp s t A) (rightComp s t A)) B ∧
      (edgeGraph (leftComp s t A) (rightComp s t A) B).IsTree := by
  classical
  let L:=leftComp s t A
  let R:=rightComp s t A
  have hconn:(edgeGraph L R (univ:Set V)).Connected:=componentGraph_connected s t A hG
  obtain ⟨B,hB⟩:=(graphMatroid L R).exists_isBase
  obtain ⟨hT,hcard⟩:=(graphMatroid_base_iff L R hconn B).mp hB
  have hi:LinearIndepOn ℚ (incidenceVec L R) B :=(graphMatroid_indep L R B).mp hB.indep
  refine ⟨B,hcard,hi,?_⟩
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hT,?_⟩
  have heq:(edgeGraph L R B).edgeSet=edgeKey L R '' B:=key_edgeSet L R B (fun _=>by simp [L,R,leftComp,rightComp])
  have hinj:Set.InjOn (edgeKey L R) B:=comp_keys_injOn s t A B hi
  change (edgeGraph L R B).edgeSet.ncard+1=Nat.card (PartVertex s t A)
  rw [heq,hinj.ncard_image,Nat.card_eq_fintype_card]
  exact hcard

lemma delete_key_subgraph (s t:E→V) (A:Set E) (B:Set V)
    (hi:LinearIndepOn ℚ (incidenceVec (leftComp s t A) (rightComp s t A)) B)
    (x:V) (hx:x∈B) :
    edgeGraph (leftComp s t A) (rightComp s t A) (B\{x}) ≤
      (edgeGraph (leftComp s t A) (rightComp s t A) B).deleteEdges {edgeKey (leftComp s t A) (rightComp s t A) x} := by
  intro r a h
  obtain ⟨hne,j,hj,hor⟩:=h
  have hT:(edgeGraph (leftComp s t A) (rightComp s t A) B).Adj r a:=
    ⟨hne,j,hj.1,hor⟩
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨hT,?_⟩
  intro hmem
  have he:edgeKey (leftComp s t A) (rightComp s t A) j=s(r,a):=Sym2.eq.mpr (Sym2.rel_iff.mpr hor)
  have he':s(r,a)=edgeKey (leftComp s t A) (rightComp s t A) x:=hmem
  have hjx:=comp_keys_injOn s t A B hi hj.1 hx (he.trans he')
  exact hj.2 hjx

lemma surviving_edge (s t:E→V) (A:Set E) (S:Set V) (v:V) (hv:v∈S) :
    (edgeGraph (leftComp s t A) (rightComp s t A) S).Adj (leftComp s t A v) (rightComp s t A v) :=
  ⟨by simp [leftComp,rightComp],v,hv,Or.inl ⟨rfl,rfl⟩⟩

lemma survivor_walk (s t:E→V) (A:Set E) (S:Set V) {u v:S}
    (h:((edgeGraph s t (univ:Set E)).induce S).Reachable u v) :
    (edgeGraph (leftComp s t A) (rightComp s t A) S).Reachable
      (leftComp s t A u.val) (leftComp s t A v.val) := by
  obtain ⟨p⟩:=h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z h q ih =>
    have hxy:(edgeGraph s t (univ:Set E)).Adj x.val y.val:=h
    have hc:=same_component_of_edge s t A hxy
    have hstep:(edgeGraph (leftComp s t A) (rightComp s t A) S).Reachable
        (leftComp s t A x.val) (leftComp s t A y.val):=by
      rcases hc with hl|hr
      · rw [hl]
      · have h1:=(surviving_edge s t A S x.val x.property).reachable
        have h2:=(surviving_edge s t A S y.val y.property).reachable.symm
        rw [hr] at h1
        exact h1.trans h2
    exact hstep.trans ih

/-- p-vertex connected in the usual deletion sense; the explicit size
condition is the standard nondegenerate convention. -/
def vertexPConnected (G:SimpleGraph V) (p:ℕ) : Prop :=
  p<Fintype.card V ∧ ∀D:Set V,D.ncard<p→(G.induce Dᶜ).Connected

theorem component_cut_bound (s t:E→V) (A:Set E) (p:ℕ)
    (hG:(edgeGraph s t (univ:Set E)).Connected)
    (hPC:vertexPConnected (edgeGraph s t (univ:Set E)) p)
    (hA:2≤Fintype.card (edgeGraph s t A).ConnectedComponent)
    (hC:2≤Fintype.card (edgeGraph s t Aᶜ).ConnectedComponent) :
    p+Fintype.card (PartVertex s t A)≤Fintype.card V+2 := by
  classical
  let L:=leftComp s t A
  let R:=rightComp s t A
  obtain ⟨B,hcard,hli,hTree⟩:=component_internal_tree s t A hG hA hC
  let T:=edgeGraph L R B
  have hT:T.IsTree:=hTree
  have hTle:T≤componentGraph s t A:=by
    intro x y h
    obtain ⟨hne,v,hv,hh⟩:=h
    exact ⟨hne,v,mem_univ _,hh⟩
  have hX:∃x x':(edgeGraph s t A).ConnectedComponent,x≠x':=by
    have hN : 1<Fintype.card (edgeGraph s t A).ConnectedComponent:=by omega
    let : Nontrivial (edgeGraph s t A).ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp hN
    exact exists_pair_ne _
  have hY:∃y y':(edgeGraph s t Aᶜ).ConnectedComponent,y≠y':=by
    have hN : 1<Fintype.card (edgeGraph s t Aᶜ).ConnectedComponent:=by omega
    let : Nontrivial (edgeGraph s t Aᶜ).ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp hN
    exact exists_pair_ne _
  obtain ⟨r,a,u,v,ha,hru,hav,hua,hvr⟩:=bipartite_internal_edge T hT.connected hX hY
    (fun x y h=>componentGraph_no_left s t A x y (hTle h))
    (fun x y h=>componentGraph_no_right s t A x y (hTle h))
  obtain ⟨x,hx,hkx,_,_⟩:=key_of_adj L R B ha
  obtain ⟨y,hy,hky,hyR,_⟩:=key_of_adj L R B hru
  obtain ⟨z,hz,hkz,hzA,_⟩:=key_of_adj L R B hav
  have hyx:y≠x:=by
    intro he
    rw [he,hkx] at hky
    rcases Sym2.rel_iff.mp (Sym2.eq.mp hky) with h|h
    · exact hua h.2.symm
    · exact ha.ne h.2.symm
  have hzx:z≠x:=by
    intro he
    rw [he,hkx] at hkz
    rcases Sym2.rel_iff.mp (Sym2.eq.mp hkz) with h|h
    · exact ha.ne h.1
    · exact hvr h.1.symm
  let S:Set V:=B\{x}
  have hyS:y∈S:=⟨hy,hyx⟩
  have hzS:z∈S:=⟨hz,hzx⟩
  have hS:S.ncard+1=B.ncard:=Set.ncard_sdiff_singleton_add_one hx
  have hcomp:Sᶜ.ncard+S.ncard=Fintype.card V:=by
    rw [←Nat.card_eq_fintype_card]
    exact Set.ncard_compl_add_ncard S
  by_contra hbad
  have hsmall:Sᶜ.ncard<p:=by omega
  have hsurv:((edgeGraph s t (univ:Set E)).induce S).Connected:=by
    have hc:=hPC.2 Sᶜ hsmall
    have he : Sᶜᶜ=S:=compl_compl S
    rwa [he] at hc
  let Ts:=edgeGraph L R S
  have hp:Ts.Reachable (L y) (L z):=
    survivor_walk s t A S (hsurv.preconnected ⟨y,hyS⟩ ⟨z,hzS⟩)
  have hr:Ts.Reachable r (L y):=by
    rcases hyR with h|h
    · rw [←h]
    · rw [←h]
      exact (surviving_edge s t A S y hyS).reachable.symm
  have hc:Ts.Reachable (L z) a:=by
    rcases hzA with h|h
    · rw [←h]
    · rw [←h]
      exact (surviving_edge s t A S z hzS).reachable
  have hreach:Ts.Reachable r a:=hr.trans (hp.trans hc)
  have hsub:Ts≤T.deleteEdges {edgeKey L R x}:=delete_key_subgraph s t A B hli x hx
  have hbridge:T.IsBridge s(r,a):=(isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) ha
  rw [isBridge_iff] at hbridge
  rw [←hkx] at hbridge
  exact hbridge (hreach.mono hsub)

theorem graphMatroid_pConnected (s t:E→V) (p:ℕ)
    (hG:(edgeGraph s t (univ:Set E)).Connected)
    (hPC:vertexPConnected (edgeGraph s t (univ:Set E)) p)
    (A:Set E) (hA:((graphMatroid s t).eRk A).toNat<(graphMatroid s t).eRank.toNat)
    (hC:((graphMatroid s t).eRk Aᶜ).toNat<(graphMatroid s t).eRank.toNat) :
    (graphMatroid s t).eRank.toNat+p-1 ≤
      ((graphMatroid s t).eRk A).toNat+((graphMatroid s t).eRk Aᶜ).toNat := by
  have hr:=graphMatroid_rank_connected s t hG
  have h1:=graphMatroid_rank_add s t A
  have h2:=graphMatroid_rank_add s t Aᶜ
  have hc1:2≤Fintype.card (edgeGraph s t A).ConnectedComponent:=by omega
  have hc2:2≤Fintype.card (edgeGraph s t Aᶜ).ConnectedComponent:=by omega
  have hbound:=component_cut_bound s t A p hG hPC hc1 hc2
  rw [Fintype.card_sum] at hbound
  omega

#print axioms graphMatroid_pConnected
end
end DeterminantalKneser
