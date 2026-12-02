module
public import SpokeGeometry
public import Mathlib.Tactic.Tauto
@[expose] public section
namespace FractionalForest
noncomputable section

def MeetOK {V:Type*}(p:V→RPoint)(a b c d:V)(z:RPoint):Prop :=
  (a=c ∧ b=d) ∨ (a=d ∧ b=c) ∨
    ∃ v, (v=a ∨ v=b) ∧ (v=c ∨ v=d) ∧ z=p v

def ValidDrawing {V:Type*}(G:SimpleGraph V)(p:V→RPoint):Prop :=
  Function.Injective p ∧
  (∀ a b c, G.Adj a b → OnSegment (p a) (p b) (p c) → c=a ∨ c=b) ∧
  ∀ a b c d, G.Adj a b → G.Adj c d →
    ∀ z, OnSegment (p a) (p b) z → OnSegment (p c) (p d) z →
    MeetOK p a b c d z

def FramedDrawing {V:Type*}(G:SimpleGraph V)(r:Bool→V)(p:V→RPoint):Prop :=
  ValidDrawing G p ∧ (∀ s, p (r s)=rootPoint s) ∧
  (∀ v, (∀ s, v≠r s) → trianglePort (p v)) ∧ ¬G.Adj (r false) (r true)

theorem framed_planar {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p):StraightLinePlanar G := by
  refine ⟨p,h.1.1,h.1.2.1,?_⟩
  intro a b c d ha hc
  by_cases he:a=c ∧ b=d
  · exact Or.inl he
  · by_cases hf:a=d ∧ b=c
    · exact Or.inr (Or.inl hf)
    · right;right
      intro z hz1 hz2
      exact ((h.1.2.2 a b c d ha hc z hz1 hz2).resolve_left he).resolve_left hf

theorem meet_swap_left {V:Type*}{p:V→RPoint}{a b c d:V}{z:RPoint} :
    MeetOK p a b c d z→MeetOK p b a c d z := by
  rintro (h|h|⟨v,h1,h2,h3⟩)
  · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
  · exact Or.inl ⟨h.2,h.1⟩
  · exact Or.inr (Or.inr ⟨v,h1.symm,h2,h3⟩)

theorem meet_swap_right {V:Type*}{p:V→RPoint}{a b c d:V}{z:RPoint} :
    MeetOK p a b c d z→MeetOK p a b d c z := by
  rintro (h|h|⟨v,h1,h2,h3⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨v,h1,h2.symm,h3⟩)

theorem meet_swap_edges {V:Type*}{p:V→RPoint}{a b c d:V}{z:RPoint} :
    MeetOK p a b c d z→MeetOK p c d a b z := by
  rintro (h|h|⟨v,h1,h2,h3⟩)
  · exact Or.inl ⟨h.1.symm,h.2.symm⟩
  · exact Or.inr (Or.inl ⟨h.2.symm,h.1.symm⟩)
  · exact Or.inr (Or.inr ⟨v,h2,h1,h3⟩)

theorem rootPoint_injective : Function.Injective rootPoint := by
  intro a b h
  cases a <;> cases b <;> simp_all [rootPoint]

theorem frame_root_inj {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p):Function.Injective r := by
  intro a b he
  apply rootPoint_injective
  rw [←h.2.1 a,←h.2.1 b,he]

theorem frame_closed {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p)(v:V):closedTrianglePort (p v) := by
  by_cases hr:∃s,v=r s
  · obtain ⟨s,rfl⟩:=hr
    rw [h.2.1]
    exact root_closed s
  · exact triangle_closed (h.2.2.1 v (fun s he=>hr ⟨s,he⟩))

theorem frame_nonroot_edge {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p){a c:V}(ha:G.Adj a c):
    (∀s,a≠r s) ∨ (∀s,c≠r s) := by
  classical
  by_cases hr:∃s,a=r s
  · right
    obtain ⟨s,rfl⟩:=hr
    intro t he
    subst c
    cases s <;> cases t
    · exact ha.ne rfl
    · exact h.2.2.2 ha
    · exact h.2.2.2 ha.symm
    · exact ha.ne rfl
  · exact Or.inl (fun s he=>hr ⟨s,he⟩)

theorem frame_port_boundary_vertex {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p){b:ℕ}(j:Fin b)(v:V)
    (hb:Boundary j (portMap j (p v))) :∃s,v=r s := by
  by_contra hn
  exact strict_not_boundary
    (portMap_strict_wedge j _ (h.2.2.1 v (fun s hs=>hn ⟨s,hs⟩))) hb

theorem frame_port_boundary_edge {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p){b:ℕ}(j:Fin b){a c:V}(ha:G.Adj a c){z:RPoint}
    (hz:OnSegment (portMap j (p a)) (portMap j (p c)) z)
    (hb:Boundary j z) :
    ∃ s, (a=r s ∨ c=r s) ∧ z=childPoint j s := by
  rcases frame_nonroot_edge h ha with hA|hC
  · have he:=boundary_forces_endpoint j
      (portMap_strict_wedge j _ (h.2.2.1 a hA))
      (portMap_wedge j _ (frame_closed h c)) hz hb
    obtain ⟨s,hs⟩:=frame_port_boundary_vertex h j c (he ▸ hb)
    refine ⟨s,Or.inr hs,?_⟩
    rw [he,hs,h.2.1,portMap_root]
  · have he:=boundary_forces_endpoint j
      (portMap_strict_wedge j _ (h.2.2.1 c hC))
      (portMap_wedge j _ (frame_closed h a)) (segment_symm hz) hb
    obtain ⟨s,hs⟩:=frame_port_boundary_vertex h j a (he ▸ hb)
    refine ⟨s,Or.inl hs,?_⟩
    rw [he,hs,h.2.1,portMap_root]

theorem frame_mapped_vertex_avoid {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p){b:ℕ}(j:Fin b){a c v:V}(ha:G.Adj a c)
    (hz:OnSegment (portMap j (p a)) (portMap j (p c)) (portMap j (p v))):
    v=a ∨ v=c :=
  h.1.2.1 a c v ha ((segment_map_iff j _ _ _).mp hz)

theorem frame_mapped_edges {V:Type*}{G:SimpleGraph V}{r:Bool→V}{p:V→RPoint}
    (h:FramedDrawing G r p){b:ℕ}(j:Fin b){a c u v:V}(ha:G.Adj a c)(hu:G.Adj u v){z:RPoint}
    (hz1:OnSegment (portMap j (p a)) (portMap j (p c)) z)
    (hz2:OnSegment (portMap j (p u)) (portMap j (p v)) z) :
    MeetOK (fun v=>portMap j (p v)) a c u v z := by
  obtain ⟨x,hx,he⟩:=segment_port_preimage j _ _ _ hz1
  rw [←he] at hz2
  have hy:OnSegment (p u) (p v) x:=(segment_map_iff j _ _ _).mp hz2
  rcases h.1.2.2 a c u v ha hu x hx hy with hc|hc|⟨v,hv1,hv2,hv3⟩
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr ⟨v,hv1,hv2,by rw [←he,hv3]⟩)

end
end FractionalForest
