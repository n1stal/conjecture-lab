module
public import TDProbGraph
@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type*} [LinearOrder V]

def leafStar (S:Finset V)(E:Finset (V×V)):Finset V :=
  (supports S E).filter (fun v=>leafCount S E v=deg S E v)

def leafBad (S:Finset V)(E:Finset (V×V)):Finset V :=
  (supports S E).filter (fun v=>deg S E v=2 ∧ leafCount S E v=1 ∧ Disjoint (nbr S E v) (supports S E))

def liveNbr (S:Finset V)(E:Finset (V×V))(v:V):Finset V :=
  (nbr S E v).filter (fun u=>deg S E u≠1)

theorem liveNbr_card (S:Finset V)(E:Finset (V×V))(v:V):
    (liveNbr S E v).card=deg S E v-leafCount S E v:=by
  have hc:=card_filter_add_card_filter_not (s:=nbr S E v) (fun u=>deg S E u=1)
  exact Nat.eq_sub_of_add_eq (by simpa [liveNbr,leafCount,deg,add_comm] using hc)

theorem leafStar_choice {S:Finset V}{E:Finset (V×V)}(h:Good S E)(z:↥(leafStar S E)):
    ∃u∈leaves S E,Adj E z.val u:=by
  have hp:z.val∈supports S E:=(mem_filter.mp z.property).1
  obtain ⟨u,hu,h1⟩:=(leafCount_pos_iff h.1 z.val).1 (mem_filter.mp hp).2
  exact ⟨u,mem_filter.mpr ⟨(adj_mem h.1 hu).2.1,h1⟩,hu⟩

theorem leafBad_choice {S:Finset V}{E:Finset (V×V)}(h:Good S E)(b:↥(leafBad S E)):
    ∃u∈freeVerts S E,Adj E b.val u:=by
  obtain ⟨hp,hk,hr,hd⟩:=mem_filter.mp b.property
  have hc:(liveNbr S E b.val).card=1:=by rw[liveNbr_card,hk,hr]
  obtain ⟨u,hu⟩:=card_pos.mp (by omega : 0<(liveNbr S E b.val).card)
  obtain ⟨hn,hu1⟩:=mem_filter.mp hu
  have ha:Adj E b.val u:=(nbr_mem h.1 _ _).1 hn
  have huP:u∉supports S E:=fun hh=>disjoint_left.mp hd hn hh
  have huR:u∈freeVerts S E:=by
    simp[freeVerts,leaves,(adj_mem h.1 ha).2.1,hu1,huP]
  exact ⟨u,huR,ha⟩

structure LeafSelection (S:Finset V)(E:Finset (V×V)) where
  U : Finset V
  W : Finset V
  hU : U⊆freeVerts S E
  hW : W⊆leaves S E
  cardU : U.card≤(leafBad S E).card
  cardW : W.card≤(leafStar S E).card
  domBad : ∀v∈leafBad S E,∃u∈U,Adj E v u
  domU : ∀u∈U,∃v∈supports S E,Adj E u v
  domStar : ∀v∈leafStar S E,∃u∈W,Adj E v u

noncomputable def leafSelection {S:Finset V}{E:Finset (V×V)}(h:Good S E):LeafSelection S E:=by
  classical
  choose g hg hga using (leafBad_choice h)
  choose f hf hfa using (leafStar_choice h)
  refine ⟨(leafBad S E).attach.image g,(leafStar S E).attach.image f,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hu
    exact hg b
  · intro u hu
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hu
    exact hf z
  · exact card_image_le.trans (by simp)
  · exact card_image_le.trans (by simp)
  · intro v hv
    exact ⟨g ⟨v,hv⟩,mem_image.mpr ⟨⟨v,hv⟩,mem_attach _ _,rfl⟩,hga ⟨v,hv⟩⟩
  · intro u hu
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hu
    exact ⟨b.val,(mem_filter.mp b.property).1,adj_symm (hga _)⟩
  · intro v hv
    exact ⟨f ⟨v,hv⟩,mem_image.mpr ⟨⟨v,hv⟩,mem_attach _ _,rfl⟩,hfa ⟨v,hv⟩⟩

def LeafSelection.pre {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E):Finset V :=
  supports S E ∪ (Q.U ∪ Q.W)

def LeafSelection.vars {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E):Finset V :=
  freeVerts S E \ Q.U

def LeafSelection.labels {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E):Finset V :=
  S.filter (fun v=>Disjoint (nbr S E v) Q.pre)

theorem LeafSelection.pre_subset {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E):
    Q.pre⊆S:=by
  unfold pre
  apply union_subset (filter_subset _ _)
  exact union_subset (Q.hU.trans sdiff_subset) (Q.hW.trans (filter_subset _ _))

theorem LeafSelection.vars_subset {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E):
    Q.vars⊆S:=sdiff_subset.trans sdiff_subset

theorem LeafSelection.label_undominated {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E)
    (h:GraphValid S E){v u:V}(hv:v∈Q.labels)(hu:Adj E v u):u∉Q.pre:=fun hp=>
  disjoint_left.mp (mem_filter.mp hv).2 ((nbr_mem h _ _).2 hu) hp

theorem LeafSelection.not_label_of_adj {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E)
    (h:GraphValid S E){v u:V}(hu:u∈Q.pre)(ha:Adj E v u):v∉Q.labels:=fun hv=>
  Q.label_undominated h hv ha hu

theorem LeafSelection.no_leaf_label {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E)
    (h:Good S E){v:V}(hv:v∈leaves S E):v∉Q.labels:=by
  obtain ⟨u,hu,ha⟩:=leaves_dom_support h hv
  exact Q.not_label_of_adj h.1 (mem_union_left _ hu) ha

theorem LeafSelection.no_bad_label {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E)
    (h:Good S E){v:V}(hv:v∈leafBad S E):v∉Q.labels:=by
  obtain ⟨u,hu,ha⟩:=Q.domBad v hv
  exact Q.not_label_of_adj h.1 (mem_union_right _ (mem_union_left _ hu)) ha

theorem LeafSelection.no_star_label {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E)
    (h:Good S E){v:V}(hv:v∈leafStar S E):v∉Q.labels:=by
  obtain ⟨u,hu,ha⟩:=Q.domStar v hv
  exact Q.not_label_of_adj h.1 (mem_union_right _ (mem_union_right _ hu)) ha

theorem LeafSelection.no_U_label {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E)
    (h:Good S E){v:V}(hv:v∈Q.U):v∉Q.labels:=by
  obtain ⟨u,hu,ha⟩:=Q.domU v hv
  exact Q.not_label_of_adj h.1 (mem_union_left _ hu) ha

theorem LeafSelection.label_nb_subset {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E)
    (h:Good S E){v:V}(hv:v∈Q.labels):liveNbr S E v⊆Q.vars:=by
  intro u hu
  obtain ⟨hun,hu1⟩:=mem_filter.mp hu
  have ha:Adj E v u:=(nbr_mem h.1 _ _).1 hun
  have hup:=Q.label_undominated h.1 hv ha
  have hup':u∉supports S E:=fun hp=>hup (mem_union_left _ hp)
  have huU:u∉Q.U:=fun hm=>hup (mem_union_right _ (mem_union_left _ hm))
  have hus: u∈S:=(adj_mem h.1 ha).2.1
  simp[vars,freeVerts,leaves,hu1,hup',hus,huU]

theorem LeafSelection.label_nb_pos {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E)
    (h:Good S E){v:V}(hv:v∈Q.labels):1≤(liveNbr S E v).card:=by
  rw[liveNbr_card]
  have hvs: v∈S:=(mem_filter.mp hv).1
  have hk:=h.2.1 v hvs
  have hr:=leafCount_le S E v
  by_contra! hn
  have he:leafCount S E v=deg S E v:=by omega
  have hz:v∈leafStar S E:=mem_filter.mpr ⟨mem_filter.mpr ⟨hvs,by omega⟩,he⟩
  exact Q.no_star_label h hz hv

theorem LeafSelection.card_budget {S:Finset V}{E:Finset (V×V)}(Q:LeafSelection S E):
    6*Q.pre.card+2*Q.vars.card ≤
      6*(supports S E).card+2*(freeVerts S E).card+6*(leafStar S E).card+3*(leafBad S E).card+Q.U.card:=by
  have hpre:Q.pre.card≤(supports S E).card+Q.U.card+Q.W.card:=by
    unfold pre
    have h1:=card_union_le (supports S E) (Q.U∪Q.W)
    have h2:=card_union_le Q.U Q.W
    omega
  have hv:Q.vars.card+Q.U.card=(freeVerts S E).card:=by
    unfold vars
    simpa[sdiff_union_of_subset Q.hU] using
      (card_union_of_disjoint (disjoint_sdiff : Disjoint Q.U (freeVerts S E\Q.U)).symm).symm
  have hB:=Q.cardU
  have hZ:=Q.cardW
  omega

end TotalAnnihilation
