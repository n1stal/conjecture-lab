module
public import FrameDrawing
@[expose] public section
namespace FractionalForest
noncomputable section

abbrev BranchVertex (b:ℕ)(V:Type*) := Bool ⊕ (Fin b×V)

inductive AttachAdj {V:Type*}(b:ℕ)(G:SimpleGraph V)(r:Bool→V) :
    BranchVertex b V→BranchVertex b V→Prop where
  | spoke (s:Bool)(j:Fin b)(t:Bool) : AttachAdj b G r (.inl s) (.inr (j,r t))
  | spokeRev (s:Bool)(j:Fin b)(t:Bool) : AttachAdj b G r (.inr (j,r t)) (.inl s)
  | inner (j:Fin b)(a c:V)(h:G.Adj a c) : AttachAdj b G r (.inr (j,a)) (.inr (j,c))

def attachGraph {V:Type*}(b:ℕ)(G:SimpleGraph V)(r:Bool→V):SimpleGraph (BranchVertex b V) where
  Adj:=AttachAdj b G r
  symm:=by
    constructor
    intro a c h
    cases h with
    | spoke s j t => exact .spokeRev s j t
    | spokeRev s j t => exact .spoke s j t
    | inner j a c h => exact .inner j c a h.symm
  loopless:=by
    constructor
    intro a h
    cases h with
    | inner j a c h => exact h.ne rfl

def attachPoint {V:Type*}{b:ℕ}(p:V→RPoint):BranchVertex b V→RPoint
  | .inl s => rootPoint s
  | .inr (j,v) => portMap j (p v)

theorem attach_child_root {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p){b:ℕ}(j:Fin b)(s:Bool):
    attachPoint p (.inr (j,r s))=childPoint j s := by
  change portMap j (p (r s))=childPoint j s
  rw [h.2.1,portMap_root]

theorem wedge_not_root {b:ℕ}{j:Fin b}{s:Bool}{z:RPoint}(h:Wedge j z):z≠rootPoint s := by
  intro he
  subst z
  cases s
  · have hh:=h.1
    norm_num [rootPoint] at hh
  · have hh:=h.2.1
    norm_num [rootPoint] at hh

theorem attachPoint_injective {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p)(b:ℕ):Function.Injective (@attachPoint V b p) := by
  intro x y he
  rcases x with s|⟨j,v⟩ <;> rcases y with t|⟨k,w⟩
  · exact congrArg Sum.inl (rootPoint_injective he)
  · exact False.elim (wedge_not_root (portMap_wedge k _ (frame_closed h w)) he.symm)
  · exact False.elim (wedge_not_root (portMap_wedge j _ (frame_closed h v)) he)
  · change portMap j (p v)=portMap k (p w) at he
    have hj:k=j:=by
      by_contra hn
      have hw : Wedge k (portMap j (p v)) := by rw [he]; exact portMap_wedge k _ (frame_closed h w)
      exact wedge_disjoint hn (portMap j (p v)) hw (portMap_wedge j _ (frame_closed h v))
    subst k
    have hw : v=w := h.1.1 (portMap_injective j he)
    subst w
    rfl

theorem attach_spoke_avoid {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p){b:ℕ}(s:Bool)(j:Fin b)(t:Bool)(v:BranchVertex b V)
    (hz:Spoke s j t (attachPoint p v)):
    v=.inl s ∨ v=.inr (j,r t) := by
  rcases v with u|⟨k,w⟩
  · left
    exact congrArg Sum.inl (spoke_parent_unique hz).symm
  · have hw:=portMap_wedge k _ (frame_closed h w)
    have hh:=spoke_wedge hz hw
    have hj:j=k:=hh.1
    subst k
    obtain ⟨u,hu⟩:=frame_port_boundary_vertex h j w hh.2
    subst w
    rw [attach_child_root h] at hz
    have ht:= (spoke_child_unique hz).2
    subst u
    exact Or.inr rfl

theorem attach_inner_avoid {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p){b:ℕ}(j:Fin b)(a c:V)(ha:G.Adj a c)(v:BranchVertex b V)
    (hz:OnSegment (portMap j (p a)) (portMap j (p c)) (attachPoint p v)):
    v=.inr (j,a) ∨ v=.inr (j,c) := by
  have hw:=wedge_segment j (portMap_wedge j _ (frame_closed h a))
    (portMap_wedge j _ (frame_closed h c)) hz
  rcases v with s|⟨k,w⟩
  · exact False.elim (wedge_not_root hw rfl)
  · have hj:j=k:=by
      by_contra hn
      exact wedge_disjoint hn _ hw (portMap_wedge k _ (frame_closed h w))
    subst k
    rcases frame_mapped_vertex_avoid h j ha hz with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem attach_spokes_meet {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p){b:ℕ}(s u:Bool)(j k:Fin b)(t v:Bool){z:RPoint}
    (h1:Spoke s j t z)(h2:Spoke u k v z):
    MeetOK (attachPoint p) (.inl s) (.inr (j,r t)) (.inl u) (.inr (k,r v)) z := by
  rcases spoke_meet h1 h2 with ⟨rfl,rfl,rfl⟩|⟨rfl,hz⟩|⟨rfl,rfl,hz⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (Or.inr ⟨.inl s,Or.inl rfl,Or.inl rfl,hz⟩)
  · refine Or.inr (Or.inr ⟨.inr (j,r t),Or.inr rfl,Or.inr rfl,?_⟩)
    rw [attach_child_root h]
    exact hz

theorem attach_spoke_inner_meet {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p){b:ℕ}(s:Bool)(j k:Fin b)(t:Bool)(a c:V)(ha:G.Adj a c){z:RPoint}
    (h1:Spoke s j t z)
    (h2:OnSegment (portMap k (p a)) (portMap k (p c)) z):
    MeetOK (attachPoint p) (.inl s) (.inr (j,r t)) (.inr (k,a)) (.inr (k,c)) z := by
  have hw:=wedge_segment k (portMap_wedge k _ (frame_closed h a))
    (portMap_wedge k _ (frame_closed h c)) h2
  obtain ⟨rfl,hb⟩:=spoke_wedge h1 hw
  obtain ⟨u,hu,he⟩:=frame_port_boundary_edge h j ha h2 hb
  rw [he] at h1
  have ht: t=u:=(spoke_child_unique h1).2
  subst u
  refine Or.inr (Or.inr ⟨.inr (j,r t),Or.inr rfl,?_,?_⟩)
  · rcases hu with hA|hC
    · exact Or.inl (by rw [hA])
    · exact Or.inr (by rw [hC])
  · rw [attach_child_root h]
    exact he

theorem attach_inners_meet {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p){b:ℕ}(j k:Fin b)(a c u v:V)(ha:G.Adj a c)(hu:G.Adj u v){z:RPoint}
    (h1:OnSegment (portMap j (p a)) (portMap j (p c)) z)
    (h2:OnSegment (portMap k (p u)) (portMap k (p v)) z):
    MeetOK (attachPoint p) (.inr (j,a)) (.inr (j,c)) (.inr (k,u)) (.inr (k,v)) z := by
  have hj:j=k:=by
    by_contra hn
    exact wedge_disjoint hn z
      (wedge_segment j (portMap_wedge j _ (frame_closed h a)) (portMap_wedge j _ (frame_closed h c)) h1)
      (wedge_segment k (portMap_wedge k _ (frame_closed h u)) (portMap_wedge k _ (frame_closed h v)) h2)
  subst k
  rcases frame_mapped_edges h j ha hu h1 h2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨x,hx1,hx2,hx3⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · refine Or.inr (Or.inr ⟨.inr (j,x),?_,?_,hx3⟩)
    · rcases hx1 with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases hx2 with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem attach_framed {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p)(b:ℕ):
    FramedDrawing (attachGraph b G r) Sum.inl (attachPoint p) := by
  refine ⟨⟨attachPoint_injective h b,?_,?_⟩,?_,?_,?_⟩
  · intro a c v ha hz
    change AttachAdj b G r a c at ha
    cases ha with
    | spoke s j t =>
      rw [attach_child_root h] at hz
      exact attach_spoke_avoid h s j t v hz
    | spokeRev s j t =>
      rw [attach_child_root h] at hz
      exact (attach_spoke_avoid h s j t v (segment_symm hz)).symm
    | inner j a c ha => exact attach_inner_avoid h j a c ha v hz
  · intro a c u v ha hu z hz1 hz2
    change AttachAdj b G r a c at ha
    change AttachAdj b G r u v at hu
    cases ha with
    | spoke s j t =>
      rw [attach_child_root h] at hz1
      cases hu with
      | spoke u k v =>
        rw [attach_child_root h] at hz2
        exact attach_spokes_meet h s u j k t v hz1 hz2
      | spokeRev u k v =>
        rw [attach_child_root h] at hz2
        exact meet_swap_right (attach_spokes_meet h s u j k t v hz1 (segment_symm hz2))
      | inner k u v hu =>
        exact attach_spoke_inner_meet h s j k t u v hu hz1 hz2
    | spokeRev s j t =>
      rw [attach_child_root h] at hz1
      cases hu with
      | spoke u k v =>
        rw [attach_child_root h] at hz2
        exact meet_swap_left (attach_spokes_meet h s u j k t v (segment_symm hz1) hz2)
      | spokeRev u k v =>
        rw [attach_child_root h] at hz2
        exact meet_swap_left (meet_swap_right (attach_spokes_meet h s u j k t v
          (segment_symm hz1) (segment_symm hz2)))
      | inner k u v hu =>
        exact meet_swap_left (attach_spoke_inner_meet h s j k t u v hu (segment_symm hz1) hz2)
    | inner j a c ha =>
      cases hu with
      | spoke s k t =>
        rw [attach_child_root h] at hz2
        exact meet_swap_edges (attach_spoke_inner_meet h s k j t a c ha hz2 hz1)
      | spokeRev s k t =>
        rw [attach_child_root h] at hz2
        exact meet_swap_right (meet_swap_edges (attach_spoke_inner_meet h s k j t a c ha
          (segment_symm hz2) hz1))
      | inner k u v hu =>
        exact attach_inners_meet h j k a c u v ha hu hz1 hz2
  · intro s
    rfl
  · intro v hv
    rcases v with s|⟨j,w⟩
    · exact False.elim (hv s rfl)
    · exact wedge_inside_parent j _ (portMap_wedge j _ (frame_closed h w))
  · intro h
    change AttachAdj b G r (.inl false) (.inl true) at h
    cases h

end
end FractionalForest
