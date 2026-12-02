module
public import PlanarGeom
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace FractionalForest
noncomputable section

def rootPoint (s:Bool) : RPoint := (if s then 1 else 0,0)
def trianglePort (x:RPoint) : Prop :=
  0 < x.2 ∧ x.2 < 2*x.1 ∧ x.2 < 2*(1-x.1)
def closedTrianglePort (x:RPoint) : Prop :=
  0 ≤ x.2 ∧ x.2 ≤ 2*x.1 ∧ x.2 ≤ 2*(1-x.1)

def loHeight {b:ℕ}(j:Fin b):ℝ := (2*(j.val:ℝ)+1)/(2*(b:ℝ)+1)
def hiHeight {b:ℕ}(j:Fin b):ℝ := (2*(j.val:ℝ)+2)/(2*(b:ℝ)+1)
def childHeight {b:ℕ}(j:Fin b)(s:Bool):ℝ := if s then hiHeight j else loHeight j
def portScale (b:ℕ):ℝ := 1/(8*(2*(b:ℝ)+1))
def portMap {b:ℕ}(j:Fin b)(x:RPoint):RPoint :=
  (1/2 + portScale b*x.2, loHeight j + (hiHeight j-loHeight j)*x.1)
def childPoint {b:ℕ}(j:Fin b)(s:Bool):RPoint := (1/2, childHeight j s)

theorem heights {b:ℕ}(j:Fin b):0<loHeight j ∧ loHeight j<hiHeight j ∧ hiHeight j<1 := by
  have hj : (j.val:ℝ)+1≤(b:ℝ) := by exact_mod_cast j.isLt
  have hd : 0<2*(b:ℝ)+1 := by positivity
  unfold loHeight hiHeight
  refine ⟨by positivity,?_,?_⟩
  · exact (div_lt_div_iff_of_pos_right hd).2 (by linarith)
  · apply (div_lt_iff₀ hd).2
    linarith

theorem height_gap {b:ℕ}{j k:Fin b}(h:j<k): hiHeight j < loHeight k := by
  have hj : j.val+1≤k.val := h
  have hr : (j.val:ℝ)+1≤(k.val:ℝ) := by exact_mod_cast hj
  unfold hiHeight loHeight
  apply (div_lt_div_iff_of_pos_right (by positivity : 0<2*(b:ℝ)+1)).2
  linarith

theorem height_bounds {b:ℕ}(j:Fin b)(s:Bool) :
    loHeight j≤childHeight j s ∧ childHeight j s≤hiHeight j := by
  cases s <;> simp [childHeight,(heights j).2.1.le]

theorem childHeight_inj {b:ℕ}{j k:Fin b}{s t:Bool}
    (h:childHeight j s=childHeight k t): j=k ∧ s=t := by
  have hjk : j=k := by
    rcases lt_trichotomy j k with hlt|heq|hgt
    · have hgap:=height_gap hlt
      have h1:childHeight j s≤hiHeight j:=(height_bounds j s).2
      have h2:loHeight k≤childHeight k t:=(height_bounds k t).1
      linarith
    · exact heq
    · have hgap:=height_gap hgt
      have h1:childHeight k t≤hiHeight k:=(height_bounds k t).2
      have h2:loHeight j≤childHeight j s:=(height_bounds j s).1
      linarith
  subst k
  refine ⟨rfl,?_⟩
  cases s <;> cases t <;> simp_all [childHeight, (heights j).2.1.ne, (heights j).2.1.ne']

theorem portMap_root {b:ℕ}(j:Fin b)(s:Bool) : portMap j (rootPoint s)=childPoint j s := by
  cases s <;> simp [portMap,rootPoint,childPoint,childHeight]

theorem triangle_closed {x:RPoint}(h:trianglePort x):closedTrianglePort x :=
  ⟨h.1.le,h.2.1.le,h.2.2.le⟩

theorem root_closed (s:Bool):closedTrianglePort (rootPoint s) := by
  cases s <;> norm_num [closedTrianglePort,rootPoint]

theorem closed_bounds {x:RPoint}(h:closedTrianglePort x):
    0≤x.1 ∧ x.1≤1 ∧ 0≤x.2 ∧ x.2≤1 := by
  rcases h with ⟨h0,h1,h2⟩
  exact ⟨by linarith,by linarith,h0,by linarith⟩

theorem port_scale_pos (b:ℕ):0<portScale b := by unfold portScale; positivity

theorem port_delta {b:ℕ}(j:Fin b):hiHeight j-loHeight j = 8*portScale b := by
  unfold hiHeight loHeight portScale
  field_simp
  ring

theorem port_scale_le (b:ℕ):portScale b≤1/8 := by
  unfold portScale
  apply (div_le_iff₀ (by positivity : 0<8*(2*(b:ℝ)+1))).2
  have hb : 0≤(b:ℝ) := Nat.cast_nonneg _
  linarith

/-- A child port is to the right of the transverse line, between the two
    rays from the right parent to its two child endpoints. -/
def Wedge {b:ℕ}(j:Fin b)(z:RPoint):Prop :=
  1/2≤z.1 ∧ z.1<1 ∧
  2*loHeight j*(1-z.1)≤z.2 ∧ z.2≤2*hiHeight j*(1-z.1)
def StrictWedge {b:ℕ}(j:Fin b)(z:RPoint):Prop :=
  1/2<z.1 ∧ z.1<1 ∧
  2*loHeight j*(1-z.1)<z.2 ∧ z.2<2*hiHeight j*(1-z.1)

theorem portMap_wedge {b:ℕ}(j:Fin b)(x:RPoint)(hx:closedTrianglePort x):
    Wedge j (portMap j x) := by
  have hh:=heights j
  have hpos:=port_scale_pos b
  have hle:=port_scale_le b
  have hd:=port_delta j
  rcases closed_bounds hx with ⟨hx0,hx1,hy0,hy1⟩
  have hxy:=hx.2.2
  have hprod0:0≤portScale b*x.2:=mul_nonneg hpos.le hy0
  have hprod1:portScale b*x.2≤portScale b:=by
    simpa using mul_le_mul_of_nonneg_left hy1 hpos.le
  have hp2:0≤(hiHeight j-loHeight j)*x.1:=mul_nonneg (sub_nonneg.mpr hh.2.1.le) hx0
  have hcoef : 0≤2*hiHeight j*portScale b := mul_nonneg (mul_nonneg (by norm_num) (hh.1.trans hh.2.1).le) hpos.le
  have hmul:=mul_le_mul_of_nonneg_left hxy hcoef
  have hcomp : 4*hiHeight j*portScale b ≤ hiHeight j-loHeight j := by
    rw [hd]
    nlinarith [mul_le_mul_of_nonneg_right hh.2.2.le hpos.le]
  have hmul2:=mul_le_mul_of_nonneg_right hcomp (sub_nonneg.mpr hx1)
  have hlo :0≤2*loHeight j*portScale b*x.2 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh.1.le) hpos.le) hy0
  unfold Wedge portMap
  dsimp
  exact ⟨by linarith,by linarith,by nlinarith,by nlinarith⟩

theorem portMap_strict_wedge {b:ℕ}(j:Fin b)(x:RPoint)(hx:trianglePort x):
    StrictWedge j (portMap j x) := by
  have hh:=heights j
  have hpos:=port_scale_pos b
  have hd:=port_delta j
  have hw:=portMap_wedge j x (triangle_closed hx)
  have hx0:0<x.1 := by linarith [hx.1,hx.2.1]
  have hx1:x.1<1 := by linarith [hx.1,hx.2.2]
  have hprod0:0<portScale b*x.2:=mul_pos hpos hx.1
  have hp2:0<(hiHeight j-loHeight j)*x.1:=mul_pos (sub_pos.mpr hh.2.1) hx0
  have hcoef : 0<2*hiHeight j*portScale b := mul_pos (mul_pos (by norm_num) (hh.1.trans hh.2.1)) hpos
  have hmul:=mul_lt_mul_of_pos_left hx.2.2 hcoef
  have hcomp : 4*hiHeight j*portScale b ≤ hiHeight j-loHeight j := by
    rw [hd]
    nlinarith [mul_le_mul_of_nonneg_right hh.2.2.le hpos.le]
  have hmul2:=mul_le_mul_of_nonneg_right hcomp (sub_nonneg.mpr hx1.le)
  have hlo :0<2*loHeight j*portScale b*x.2 := mul_pos (mul_pos (mul_pos (by norm_num) hh.1) hpos) hx.1
  refine ⟨?_,hw.2.1,?_,?_⟩ <;> unfold portMap <;> dsimp <;> nlinarith

theorem wedge_inside_parent {b:ℕ}(j:Fin b)(z:RPoint)(h:Wedge j z):trianglePort z := by
  have hp:=heights j
  have h1:0<1-z.1:=sub_pos.mpr h.2.1
  have hlo:0<2*loHeight j*(1-z.1):=mul_pos (mul_pos (by norm_num) hp.1) h1
  have hhi:2*hiHeight j*(1-z.1)<2*(1-z.1):=by
    nlinarith [mul_lt_mul_of_pos_right hp.2.2 h1]
  exact ⟨hlo.trans_le h.2.2.1,by linarith [h.1,h.2.2.2,hhi],h.2.2.2.trans_lt hhi⟩

theorem wedge_disjoint {b:ℕ}{j k:Fin b}(hjk:j≠k)(z:RPoint)
    (hj:Wedge j z)(hk:Wedge k z):False := by
  rcases lt_or_gt_of_ne hjk with hlt|hgt
  · have hgap:=height_gap hlt
    have hpos:0<1-z.1:=sub_pos.mpr hj.2.1
    have hh:=mul_lt_mul_of_pos_right hgap hpos
    nlinarith [hj.2.2.2,hk.2.2.1]
  · have hgap:=height_gap hgt
    have hpos:0<1-z.1:=sub_pos.mpr hk.2.1
    have hh:=mul_lt_mul_of_pos_right hgap hpos
    nlinarith [hk.2.2.2,hj.2.2.1]

theorem portMap_injective {b:ℕ}(j:Fin b):Function.Injective (portMap j) := by
  intro x y h
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  change 1/2+portScale b*x.2=1/2+portScale b*y.2 at h1
  change loHeight j+(hiHeight j-loHeight j)*x.1=loHeight j+(hiHeight j-loHeight j)*y.1 at h2
  have hp:=port_scale_pos b
  have hd:0<hiHeight j-loHeight j:=sub_pos.mpr (heights j).2.1
  apply Prod.ext
  · exact mul_left_cancel₀ hd.ne' (by linarith)
  · exact mul_left_cancel₀ hp.ne' (by linarith)

theorem segment_map_iff {b:ℕ}(j:Fin b)(x y z:RPoint) :
    OnSegment (portMap j x) (portMap j y) (portMap j z) ↔ OnSegment x y z := by
  constructor
  · rintro ⟨t,h0,h1,hx,hy⟩
    have hh:portMap j z=portMap j ((1-t)*x.1+t*y.1,(1-t)*x.2+t*y.2) := by
      apply Prod.ext
      · unfold portMap at hx ⊢
        dsimp at hx ⊢
        rw [hx]
        ring
      · unfold portMap at hy ⊢
        dsimp at hy ⊢
        rw [hy]
        ring
    have he:=portMap_injective j hh
    exact ⟨t,h0,h1,congrArg Prod.fst he,congrArg Prod.snd he⟩
  · rintro ⟨t,h0,h1,hx,hy⟩
    refine ⟨t,h0,h1,?_,?_⟩ <;> unfold portMap <;> dsimp <;> simp only [hx,hy] <;> ring

theorem segment_port_preimage {b:ℕ}(j:Fin b)(a c z:RPoint)
    (h:OnSegment (portMap j a) (portMap j c) z):
    ∃ x:RPoint, OnSegment a c x ∧ portMap j x=z := by
  obtain ⟨t,h0,h1,hx,hy⟩:=h
  let x:RPoint:=((1-t)*a.1+t*c.1,(1-t)*a.2+t*c.2)
  refine ⟨x,⟨t,h0,h1,rfl,rfl⟩,?_⟩
  apply Prod.ext
  · unfold portMap at hx ⊢
    dsimp [x] at hx ⊢
    rw [hx]
    ring
  · unfold portMap at hy ⊢
    dsimp [x] at hy ⊢
    rw [hy]
    ring

theorem wedge_segment {b:ℕ}(j:Fin b){a c z:RPoint}
    (ha:Wedge j a)(hc:Wedge j c)(hz:OnSegment a c z):Wedge j z := by
  obtain ⟨t,h0,h1,hx,hy⟩:=hz
  have hta:0≤1-t:=sub_nonneg.mpr h1
  have h1a:=mul_le_mul_of_nonneg_left ha.1 hta
  have h1c:=mul_le_mul_of_nonneg_left hc.1 h0
  have hi:=max_lt ha.2.1 hc.2.1
  have hi1:=mul_le_mul_of_nonneg_left (le_max_left a.1 c.1) hta
  have hi2:=mul_le_mul_of_nonneg_left (le_max_right a.1 c.1) h0
  have hl1:=mul_le_mul_of_nonneg_left ha.2.2.1 hta
  have hl2:=mul_le_mul_of_nonneg_left hc.2.2.1 h0
  have hu1:=mul_le_mul_of_nonneg_left ha.2.2.2 hta
  have hu2:=mul_le_mul_of_nonneg_left hc.2.2.2 h0
  refine ⟨by nlinarith,by nlinarith,?_,?_⟩ <;> rw [hx,hy] <;> nlinarith

end
end FractionalForest
