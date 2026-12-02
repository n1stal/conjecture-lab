module
public import PortGeometry
@[expose] public section
namespace FractionalForest
noncomputable section

def Spoke {b:ℕ}(s:Bool)(j:Fin b)(t:Bool)(z:RPoint):Prop :=
  OnSegment (rootPoint s) (childPoint j t) z

def Boundary {b:ℕ}(j:Fin b)(z:RPoint):Prop :=
  z.1=1/2 ∨ z.2=2*loHeight j*(1-z.1) ∨ z.2=2*hiHeight j*(1-z.1)

theorem strict_not_boundary {b:ℕ}{j:Fin b}{z:RPoint}
    (h:StrictWedge j z):¬Boundary j z := by
  rintro (h1|h2|h3)
  · linarith [h.1]
  · linarith [h.2.2.1]
  · linarith [h.2.2.2]

theorem child_wedge {b:ℕ}(j:Fin b)(t:Bool):Wedge j (childPoint j t) := by
  rw [←portMap_root]
  exact portMap_wedge j _ (root_closed t)

theorem left_spoke {b:ℕ}{j:Fin b}{t:Bool}{z:RPoint}(h:Spoke false j t z) :
    0≤z.1 ∧ z.1≤1/2 ∧ z.2=2*childHeight j t*z.1 := by
  obtain ⟨a,ha,hb,hx,hy⟩:=h
  simp [rootPoint,childPoint] at hx hy
  refine ⟨by linarith,by linarith,?_⟩
  rw [hx,hy]
  ring

theorem right_spoke {b:ℕ}{j:Fin b}{t:Bool}{z:RPoint}(h:Spoke true j t z) :
    1/2≤z.1 ∧ z.1≤1 ∧ z.2=2*childHeight j t*(1-z.1) := by
  obtain ⟨a,ha,hb,hx,hy⟩:=h
  simp [rootPoint,childPoint] at hx hy
  refine ⟨by linarith,by linarith,?_⟩
  rw [hx,hy]
  ring

theorem spoke_child_eq {b:ℕ}{s:Bool}{j:Fin b}{t:Bool}{z:RPoint}
    (h:Spoke s j t z)(hx:z.1=1/2):z=childPoint j t := by
  cases s
  · have hh:=(left_spoke h).2.2
    apply Prod.ext
    · exact hx
    · dsimp [childPoint];rw [hx] at hh;linarith
  · have hh:=(right_spoke h).2.2
    apply Prod.ext
    · exact hx
    · dsimp [childPoint];rw [hx] at hh;linarith

theorem spoke_child_unique {b:ℕ}{s:Bool}{j k:Fin b}{t u:Bool}
    (h:Spoke s j t (childPoint k u)):j=k ∧ t=u := by
  have hh:=spoke_child_eq h rfl
  exact childHeight_inj (congrArg Prod.snd hh).symm

theorem spoke_parent_unique {b:ℕ}{s u:Bool}{j:Fin b}{t:Bool}
    (h:Spoke s j t (rootPoint u)):s=u := by
  cases s <;> cases u
  · rfl
  · have hh:=(left_spoke h).2.1
    norm_num [rootPoint] at hh
  · have hh:=(right_spoke h).1
    norm_num [rootPoint] at hh
  · rfl

theorem spoke_meet {b:ℕ}{s u:Bool}{j k:Fin b}{t v:Bool}{z:RPoint}
    (h1:Spoke s j t z)(h2:Spoke u k v z):
    (s=u ∧ j=k ∧ t=v) ∨ (s=u ∧ z=rootPoint s) ∨
      (j=k ∧ t=v ∧ z=childPoint j t) := by
  cases s <;> cases u
  · have hA:=left_spoke h1
    have hB:=left_spoke h2
    by_cases hz:z.1=0
    · right;left
      refine ⟨rfl,?_⟩
      apply Prod.ext
      · exact hz
      · simp [rootPoint,hA.2.2,hz]
    · left
      have hh:childHeight j t=childHeight k v := by
        apply mul_right_cancel₀ hz
        linarith [hA.2.2,hB.2.2]
      exact ⟨rfl,childHeight_inj hh⟩
  · have hA:=left_spoke h1
    have hB:=right_spoke h2
    have hx:z.1=1/2:=by linarith [hA.2.1,hB.1]
    have he1:=spoke_child_eq h1 hx
    have he2:=spoke_child_eq h2 hx
    have hj:=childHeight_inj (congrArg Prod.snd (he1.symm.trans he2))
    exact Or.inr (Or.inr ⟨hj.1,hj.2,he1⟩)
  · have hA:=right_spoke h1
    have hB:=left_spoke h2
    have hx:z.1=1/2:=by linarith [hA.1,hB.2.1]
    have he1:=spoke_child_eq h1 hx
    have he2:=spoke_child_eq h2 hx
    have hj:=childHeight_inj (congrArg Prod.snd (he1.symm.trans he2))
    exact Or.inr (Or.inr ⟨hj.1,hj.2,he1⟩)
  · have hA:=right_spoke h1
    have hB:=right_spoke h2
    by_cases hz:z.1=1
    · right;left
      refine ⟨rfl,?_⟩
      apply Prod.ext
      · exact hz
      · simp [rootPoint,hA.2.2,hz]
    · left
      have hne:1-z.1≠0:=by intro h;apply hz;linarith
      have hh:childHeight j t=childHeight k v := by
        apply mul_right_cancel₀ hne
        linarith [hA.2.2,hB.2.2]
      exact ⟨rfl,childHeight_inj hh⟩

theorem height_in_wedge_unique {b:ℕ}{j k:Fin b}{t:Bool}
    (hlo:loHeight k≤childHeight j t)(hhi:childHeight j t≤hiHeight k):j=k := by
  rcases lt_trichotomy j k with hlt|heq|hgt
  · have hh:=height_gap hlt
    linarith [(height_bounds j t).2]
  · exact heq
  · have hh:=height_gap hgt
    linarith [(height_bounds j t).1]

theorem spoke_wedge {b:ℕ}{s:Bool}{j k:Fin b}{t:Bool}{z:RPoint}
    (hs:Spoke s j t z)(hw:Wedge k z):j=k ∧ Boundary k z := by
  cases s
  · have hh:=left_spoke hs
    have hx:z.1=1/2:=by linarith [hh.2.1,hw.1]
    have he:=spoke_child_eq hs hx
    have hj:j=k:=by
      by_contra hn
      exact wedge_disjoint hn z (he ▸ child_wedge j t) hw
    exact ⟨hj,Or.inl hx⟩
  · have hh:=right_spoke hs
    have hpos:0<2*(1-z.1):=by linarith [hw.2.1]
    have hlo:loHeight k≤childHeight j t:=by
      apply le_of_mul_le_mul_right _ hpos
      nlinarith [hw.2.2.1,hh.2.2]
    have hhi:childHeight j t≤hiHeight k:=by
      apply le_of_mul_le_mul_right _ hpos
      nlinarith [hw.2.2.2,hh.2.2]
    have hj:=height_in_wedge_unique hlo hhi
    subst k
    exact ⟨rfl,by cases t <;> simp [Boundary,childHeight] at hh ⊢ <;> tauto⟩

theorem segment_symm {a b z:RPoint}:OnSegment a b z→OnSegment b a z := by
  rintro ⟨t,h0,h1,hx,hy⟩
  refine ⟨1-t,by linarith,by linarith,?_,?_⟩ <;> simp only [hx,hy] <;> ring

theorem strict_segment_interior {b:ℕ}(j:Fin b){a c z:RPoint}
    (ha:StrictWedge j a)(hc:Wedge j c)
    (t:ℝ)(h0:0≤t)(h1:t<1)
    (hx:z.1=(1-t)*a.1+t*c.1)(hy:z.2=(1-t)*a.2+t*c.2):StrictWedge j z := by
  have ht:0<1-t:=sub_pos.mpr h1
  have hfirst:=mul_lt_mul_of_pos_left ha.1 ht
  have hfirst2:=mul_le_mul_of_nonneg_left hc.1 h0
  have hx1:=mul_lt_mul_of_pos_left ha.2.1 ht
  have hx2:=mul_le_mul_of_nonneg_left hc.2.1.le h0
  have hlo:=mul_lt_mul_of_pos_left ha.2.2.1 ht
  have hlo2:=mul_le_mul_of_nonneg_left hc.2.2.1 h0
  have hhi:=mul_lt_mul_of_pos_left ha.2.2.2 ht
  have hhi2:=mul_le_mul_of_nonneg_left hc.2.2.2 h0
  refine ⟨by nlinarith,by nlinarith,?_,?_⟩ <;> rw [hx,hy] <;> nlinarith

theorem boundary_forces_endpoint {b:ℕ}(j:Fin b){a c z:RPoint}
    (ha:StrictWedge j a)(hc:Wedge j c)
    (hz:OnSegment a c z)(hb:Boundary j z):z=c := by
  obtain ⟨t,h0,h1,hx,hy⟩:=hz
  have ht:t=1:=by
    by_contra hn
    have hlt: t<1 := lt_of_le_of_ne h1 hn
    exact strict_not_boundary (strict_segment_interior j ha hc t h0 hlt hx hy) hb
  apply Prod.ext <;> simp [hx,hy,ht]

end
end FractionalForest
