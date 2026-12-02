module
public import Sectors

@[expose] public section
namespace DouaiRankTwo

structure LiftedRay where
  ray : Ray
  theta : ℝ
  primitive : Primitive ray
  isLift : IsLift ray theta

/-- A positively oriented, strictly ordered smooth path in an unwrapped
angular interval. The repeated end ray of a complete fan is lifted one
full turn above its start. -/
inductive OrderedPath : LiftedRay → List LiftedRay → LiftedRay → Prop
  | nil (u v : LiftedRay) :
      det u.ray v.ray=1 → u.theta<v.theta → OrderedPath u [] v
  | cons (u w v : LiftedRay) (ws : List LiftedRay) :
      det u.ray w.ray=1 → u.theta<w.theta → OrderedPath w ws v →
      OrderedPath u (w::ws) v

theorem OrderedPath.end_order {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) : u.theta<v.theta := by
  induction h with
  | nil _ _ _ ht => exact ht
  | cons _ _ _ _ _ ht _ ih => linarith

theorem OrderedPath.inside {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) : ∀ x∈xs, u.theta<x.theta ∧ x.theta<v.theta := by
  induction h with
  | nil _ _ _ _ => simp
  | cons u w v ws _ hd hp ih =>
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x
      exact ⟨hd,hp.end_order⟩
    · have hh := ih x hx
      exact ⟨by linarith,hh.2⟩

theorem OrderedPath.smooth {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) : SmoothPath u.ray (xs.map LiftedRay.ray) v.ray := by
  induction h with
  | nil _ _ hd _ => exact SmoothPath.nil _ _ hd
  | cons _ _ _ _ hd _ _ ih => exact SmoothPath.cons _ _ _ _ hd ih

theorem OrderedPath.join {u v a : LiftedRay} {l r : List LiftedRay}
    (hl : OrderedPath u l a) (hr : OrderedPath a r v) :
    OrderedPath u (l++a::r) v := by
  induction hl with
  | nil _ _ hd ht => exact OrderedPath.cons _ _ _ _ hd ht hr
  | cons _ _ _ _ hd ht _ ih => exact OrderedPath.cons _ _ _ _ hd ht (ih hr)

theorem OrderedPath.split {u v a : LiftedRay} {l r : List LiftedRay}
    (h : OrderedPath u (l++a::r) v) : OrderedPath u l a ∧ OrderedPath a r v := by
  induction l generalizing u with
  | nil =>
    cases h with
    | cons _ _ _ _ hd ht hr => exact ⟨OrderedPath.nil _ _ hd ht,hr⟩
  | cons w l ih =>
    cases h with
    | cons _ _ _ _ hd ht hs =>
      obtain ⟨hl,hr⟩ := ih hs
      exact ⟨OrderedPath.cons _ _ _ _ hd ht hl,hr⟩

theorem OrderedPath.inner_dets {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) (hspan : v.theta-u.theta<2) :
    ∀ z ∈ xs.map LiftedRay.ray, 0<det u.ray z ∧ 0<det z v.ray := by
  intro z hz
  obtain ⟨w,hw,he⟩ := List.mem_map.mp hz
  subst z
  have hwi := h.inside w hw
  exact ⟨arc_of_lift_gap u.primitive w.primitive u.isLift w.isLift hwi.1 (by linarith),
    arc_of_lift_gap w.primitive v.primitive w.isLift v.isLift hwi.2 (by linarith)⟩

theorem SmoothPath.members_primitive {u v : Ray} {xs : List Ray} (h : SmoothPath u xs v) :
    ∀ x∈xs, Primitive x := by
  induction h with
  | nil u v hd => simp
  | cons u w v ws hd ht ih =>
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · subst x; exact primitive_right hd
    · exact ih _ hx

private theorem lift_raw {u0 v0 : Ray} {xs : List Ray} (h : SmoothPath u0 xs v0)
    (a b : ℝ) (hwidth : b-a<2)
    (u v : LiftedRay) (hu : u.ray=u0) (hv : v.ray=v0)
    (huB : a≤u.theta ∧ u.theta≤b) (hvB : a≤v.theta ∧ v.theta≤b)
    (hm : ∀ z∈xs, ∃ w : LiftedRay, w.ray=z ∧ a≤w.theta ∧ w.theta≤b) :
    ∃ ys : List LiftedRay, ys.map LiftedRay.ray=xs ∧ OrderedPath u ys v := by
  induction h generalizing u v with
  | nil u0 v0 hd =>
    have he : det u.ray v.ray=1 := by simpa only [hu,hv] using hd
    have hor := lift_order_of_det u.primitive v.primitive u.isLift v.isLift
      (by linarith [huB.2,hvB.1]) (by linarith [huB.1,hvB.2]) (show 0<det u.ray v.ray by rw [he]; decide)
    exact ⟨[],rfl,OrderedPath.nil _ _ he hor⟩
  | cons u0 w0 v0 ws hd ht ih =>
    obtain ⟨w,hw,hwa,hwb⟩ := hm w0 (by simp)
    have he : det u.ray w.ray=1 := by simpa only [hu,hw] using hd
    have hor := lift_order_of_det u.primitive w.primitive u.isLift w.isLift
      (by linarith [huB.2,hwa]) (by linarith [huB.1,hwb]) (show 0<det u.ray w.ray by rw [he]; decide)
    obtain ⟨ys,hys,hyp⟩ := ih w v hw hv ⟨hwa,hwb⟩ hvB (fun z hz => hm z (by simp [hz]))
    exact ⟨w::ys,by simp [hw,hys],OrderedPath.cons _ _ _ _ he hor hyp⟩

/-- Resolve any acute open angular interval with primitive lattice
endpoint rays, preserving the strict order of lifted angles. -/
theorem resolve_lifted (u v : LiftedRay) (hord : u.theta<v.theta)
    (hspan : v.theta-u.theta<2) :
    ∃ xs : List LiftedRay, OrderedPath u xs v := by
  have hd := arc_of_lift_gap u.primitive v.primitive u.isLift v.isLift hord hspan
  obtain ⟨rs,hr,hinside⟩ := resolve_cone u.ray v.ray u.primitive v.primitive hd
  obtain ⟨ys,_,hys⟩ := lift_raw hr u.theta v.theta hspan u v rfl rfl
    ⟨le_rfl,hord.le⟩ ⟨hord.le,le_rfl⟩ (by
      intro z hz
      have hp := hr.members_primitive z hz
      obtain ⟨t,ht,hlo,hhi⟩ := exists_inner_lift u.primitive v.primitive hp u.isLift v.isLift
        hord hspan (hinside z hz).1 (hinside z hz).2
      exact ⟨⟨z,t,hp,ht⟩,rfl,hlo.le,hhi.le⟩)
  exact ⟨ys,hys⟩

theorem LiftedRay.eq_of_theta {u v : LiftedRay} (h : u.theta=v.theta) : u=v := by
  have hr := isLift_injective u.primitive v.primitive u.isLift (h.symm ▸ v.isLift)
  cases u; cases v
  congr

#print axioms resolve_lifted
end DouaiRankTwo


