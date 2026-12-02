module
public import TDSource

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V:Type*} [LinearOrder V]

def ColorBoth (S:Finset V)(E:Finset (V×V))(c:V→Bool)(v:V):Prop:=
  ∃x∈S,∃y∈S,Adj E v x∧Adj E v y∧c x≠c y

def StrongColor (S:Finset V)(E:Finset (V×V))(c:V→Bool):Prop:=
  ∀v∈S,2≤deg S E v→ColorBoth S E c v

structure ProtectedCycle (S:Finset V)(E:Finset (V×V)) where
  C : Finset V
  P : Finset (V×V)
  color : V→Bool
  Cnonempty : C.Nonempty
  subset : C⊆S
  edges_subset : P⊆E
  valid : GraphValid C P
  connected : Connected C P
  card_eq : P.card=C.card
  degree2 : ∀v∈C,deg C P v=2
  both : ∀v∈C,ColorBoth C P color v

theorem reach_mono {E F:Finset (V×V)}(h:E⊆F){u v:V}(hr:Relation.ReflTransGen (Adj E) u v):
    Relation.ReflTransGen (Adj F) u v:=by
  induction hr with
  | refl=>exact .refl
  | tail hp ha ih=>exact .tail ih (ha.imp (fun he=>h he) (fun he=>h he))

theorem reach_symm {E:Finset (V×V)}{u v:V}(hr:Relation.ReflTransGen (Adj E) u v):
    Relation.ReflTransGen (Adj E) v u:=by
  induction hr with
  | refl=>exact .refl
  | tail hp ha ih=>exact (Relation.ReflTransGen.single (adj_symm ha)).trans ih

theorem reach_closed {S T:Finset V}{E:Finset (V×V)}
    (h:ClosedPart S E T){u v:V}(hu:u∈T)(hr:Relation.ReflTransGen (Adj E) u v):v∈T:=by
  induction hr with
  | refl=>exact hu
  | tail hp ha ih=>exact h.2 _ ih _ ha

theorem conn_cross {S T:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)(hc:Connected S E)
    (hT:T⊆S)(hTn:T.Nonempty)(hne:T≠S):
    ∃u∈T,∃v∈S\T,Adj E u v:=by
  by_contra! hn
  have hcl:ClosedPart S E T:=by
    refine ⟨hT,?_⟩
    intro u hu v ha
    by_contra hv
    exact hn u hu v (mem_sdiff.mpr ⟨(adj_mem hG ha).2.1,hv⟩) ha
  obtain ⟨u,hu⟩:=hTn
  have heq:T=S:=by
    apply subset_antisymm hT
    intro v hv
    exact reach_closed hcl hu (hc u (hT hu) v hv)
  exact hne heq

theorem attach_leaf_valid {T:Finset V}{F:Finset (V×V)}(h:GraphValid T F){u w:V}
    (hu:u∈T)(hw:w∉T):
    GraphValid (insert w T) (insert (edgeOf u w) F):=by
  have hne:u≠w:=fun he=>hw (he ▸ hu)
  intro e he
  rcases mem_insert.mp he with rfl|he
  · rcases le_total u w with hh|hh
    · simp [edgeOf,min_eq_left hh,max_eq_right hh,hu,lt_of_le_of_ne hh hne]
    · simp [edgeOf,min_eq_right hh,max_eq_left hh,hu,lt_of_le_of_ne hh hne.symm]
  · exact ⟨mem_insert_of_mem (h e he).1,mem_insert_of_mem (h e he).2.1,(h e he).2.2⟩

theorem attach_leaf_adj {F:Finset (V×V)}{u w x y:V}:
    Adj (insert (edgeOf u w) F) x y ↔ Adj F x y ∨ (x=u∧y=w)∨(x=w∧y=u) :=by
  rcases le_total u w with hh|hh <;>
    simp only[Adj,edgeOf,min_eq_left hh,max_eq_right hh,min_eq_right hh,max_eq_left hh,
      mem_insert,Prod.mk.injEq] <;> tauto

theorem attach_leaf_degrees {T:Finset V}{F:Finset (V×V)}(h:GraphValid T F){u w:V}
    (hu:u∈T)(hw:w∉T):
    deg (insert w T) (insert (edgeOf u w) F) w=1 ∧
    (∀v∈T,deg (insert w T) (insert (edgeOf u w) F) v=deg T F v+if v=u then 1 else 0) :=by
  have hnew:=attach_leaf_valid h hu hw
  have hdegW:nbr (insert w T) (insert (edgeOf u w) F) w={u}:=by
    ext x
    rw[nbr_mem hnew,attach_leaf_adj,mem_singleton]
    constructor
    · rintro (hh|hh|hh)
      · exact False.elim (hw (adj_mem h hh).1)
      · exact False.elim (hw (hh.1.symm ▸ hu))
      · exact hh.2
    · intro hx;exact Or.inr (Or.inr ⟨rfl,hx⟩)
  refine ⟨by unfold deg;rw[hdegW,card_singleton],?_⟩
  intro v hv
  have hvw:v≠w:=fun he=>hw (he ▸ hv)
  by_cases hvu:v=u
  · subst v
    have hh:nbr (insert w T) (insert (edgeOf u w) F) u=insert w (nbr T F u):=by
      ext x
      rw[nbr_mem hnew,attach_leaf_adj,mem_insert,nbr_mem h]
      simp[hvw]
      tauto
    unfold deg
    rw[hh,card_insert_of_notMem (fun h=>hw (nbr_subset _ h))]
    simp
  · have hh:nbr (insert w T) (insert (edgeOf u w) F) v=nbr T F v:=by
      ext x
      rw[nbr_mem hnew,attach_leaf_adj,nbr_mem h]
      simp[hvw,hvu]
    unfold deg
    rw[hh]
    simp[hvu]

theorem attach_leaf_connected {T:Finset V}{F:Finset (V×V)}(_h:GraphValid T F)(hc:Connected T F)
    {u w:V}(hu:u∈T)(hw:w∉T):
    Connected (insert w T) (insert (edgeOf u w) F):=by
  let F':=insert (edgeOf u w) F
  have ha:Adj F' u w:=attach_leaf_adj.mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have hall:∀v∈insert w T,Relation.ReflTransGen (Adj F') u v:=by
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact .single ha
    · exact reach_mono (subset_insert _ _) (hc u hu v hv)
  intro x hx y hy
  exact (reach_symm (hall x hx)).trans (hall y hy)

theorem attach_leaf_color {T:Finset V}{F:Finset (V×V)}(h:GraphValid T F)(hmin:∀v∈T,1≤deg T F v)
    (c:V→Bool)(hc:StrongColor T F c){u w:V}(hu:u∈T)(hw:w∉T):
    ∃c':V→Bool,StrongColor (insert w T) (insert (edgeOf u w) F) c' :=by
  obtain ⟨z,hz,haz⟩:=deg_pos_iff.mp (hmin u hu)
  let c':V→Bool:=fun v=>if v=w then !c z else c v
  refine ⟨c',?_⟩
  intro v hv hdeg
  have hdegEq:=attach_leaf_degrees h hu hw
  have hvT:v∈T:=by
    rcases mem_insert.mp hv with rfl|hv
    · rw[hdegEq.1] at hdeg
      omega
    · exact hv
  have hvw:v≠w:=fun he=>hw (he ▸ hvT)
  have hPres(x:V)(hx:x∈T):c' x=c x:=by
    have hne:x≠w:=fun he=>hw (he ▸ hx)
    simp[c',hne]
  have hcOld:2≤deg T F v∨v=u:=by
    have he:=hdegEq.2 v hvT
    by_cases hneq:v=u
    · exact Or.inr hneq
    · rw[ite_eq_right hneq] at he
      exact Or.inl (by omega)
  rcases hcOld with hOld|rfl
  · obtain ⟨x,hx,y,hy,ha,hb,hne⟩:=hc v hvT hOld
    exact ⟨x,mem_insert_of_mem hx,y,mem_insert_of_mem hy,attach_leaf_adj.mpr (Or.inl ha),
      attach_leaf_adj.mpr (Or.inl hb),by rw[hPres x hx,hPres y hy];exact hne⟩
  · refine ⟨z,mem_insert_of_mem hz,w,mem_insert_self _ _,attach_leaf_adj.mpr (Or.inl haz),
      attach_leaf_adj.mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)),?_⟩
    rw[hPres z hz]
    simp[c']

theorem build_cycle_spanning {S:Finset V}{E:Finset (V×V)}(hG:GraphValid S E)(hc:Connected S E)
    (Q:ProtectedCycle S E):
    ∃F:Finset (V×V),∃c:V→Bool, Q.P⊆F∧F⊆E∧GraphValid S F∧Connected S F∧F.card=S.card∧
      (∀v∈S,1≤deg S F v)∧StrongColor S F c :=by
  classical
  have IH:∀k:ℕ,∀(T:Finset V)(F:Finset (V×V))(c:V→Bool),
      S.card-T.card=k→Q.C⊆T→T⊆S→Q.P⊆F→F⊆E→GraphValid T F→Connected T F→F.card=T.card→
      (∀v∈T,1≤deg T F v)→StrongColor T F c→
      ∃F':Finset (V×V),∃c':V→Bool,Q.P⊆F'∧F'⊆E∧GraphValid S F'∧Connected S F'∧F'.card=S.card∧
      (∀v∈S,1≤deg S F' v)∧StrongColor S F' c' :=by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro T F c hk hCT hTS hPF hFE hGF hCF hCard hMin hCol
      by_cases hEq:T=S
      · subst T
        exact ⟨F,c,hPF,hFE,hGF,hCF,hCard,hMin,hCol⟩
      · have hTn:T.Nonempty:=Q.Cnonempty.mono hCT
        obtain ⟨u,hu,w,hw,ha⟩:=conn_cross hG hc hTS hTn hEq
        let T':=insert w T
        let F':=insert (edgeOf u w) F
        have hwT:w∉T:=(mem_sdiff.mp hw).2
        have hwS:w∈S:=(mem_sdiff.mp hw).1
        have hTsub:T'⊆S:=insert_subset hwS hTS
        have hFsub:F'⊆E:=insert_subset ((adj_iff_edge hG _ _).1 ha) hFE
        have hno:edgeOf u w∉F:=by
          intro he
          exact hwT (adj_mem hGF ((adj_iff_edge hGF _ _).2 he)).2.1
        have hTcard:T'.card=T.card+1:=card_insert_of_notMem hwT
        have hFcard:F'.card=F.card+1:=card_insert_of_notMem hno
        have hsmall:S.card-T'.card<k:=by
          have hlt:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTS,hEq⟩)
          omega
        have hGC:=attach_leaf_valid hGF hu hwT
        have hCon:=attach_leaf_connected hGF hCF hu hwT
        obtain ⟨c',hc'⟩:=attach_leaf_color hGF hMin c hCol hu hwT
        have hMin':∀v∈T',1≤deg T' F' v:=by
          intro v hv
          change 1≤deg (insert w T) (insert (edgeOf u w) F) v
          have hh:=attach_leaf_degrees hGF hu hwT
          rcases mem_insert.mp hv with rfl|hv
          · exact hh.1.ge
          · have he:=hh.2 v hv
            have hml:=hMin v hv
            omega
        exact ih _ hsmall T' F' c' rfl (hCT.trans (subset_insert _ _)) hTsub
          (hPF.trans (subset_insert _ _)) hFsub hGC hCon (by omega) hMin' hc'
  exact IH _ Q.C Q.P Q.color rfl (Subset.rfl) Q.subset (Subset.rfl) Q.edges_subset Q.valid Q.connected Q.card_eq
    (fun v hv=>by rw[Q.degree2 v hv];omega) (fun v hv _=>Q.both v hv)

end TotalAnnihilation
