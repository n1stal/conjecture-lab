module
public import LiftPath

@[expose] public section
namespace DouaiRankTwo

theorem OrderedPath.self_refinement {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) :
    RefinedPath u.ray (xs.map LiftedRay.ray) (xs.map LiftedRay.ray) v.ray := by
  induction h with
  | nil u v hd _ => exact RefinedPath.nil _ _ [] hd (SmoothPath.nil _ _ hd) (by simp)
  | cons u w v ws hd _ _ ih =>
    exact RefinedPath.cons _ _ _ _ _ [] hd (SmoothPath.nil _ _ hd) (by simp) ih

/-- Every primitive ray inside a unit cone may be inserted with a
smooth ordered subdivision; no existing ray is dropped. -/
theorem insert_edge (u v z : LiftedRay) (hd : det u.ray v.ray=1)
    (huz : u.theta<z.theta) (hzv : z.theta<v.theta) (hwidth : v.theta-u.theta≤4) :
    ∃ xs : List LiftedRay, OrderedPath u xs v ∧ z∈xs ∧
      (∀ a∈xs.map LiftedRay.ray, 0<det u.ray a ∧ 0<det a v.ray) := by
  have hspan := lift_gap_of_arc u.primitive v.primitive u.isLift v.isLift
    (lt_trans huz hzv) hwidth (show 0<det u.ray v.ray by rw [hd]; decide)
  obtain ⟨l,hl⟩ := resolve_lifted u z huz (by linarith)
  obtain ⟨r,hr⟩ := resolve_lifted z v hzv (by linarith)
  have hh := hl.join hr
  exact ⟨l++z::r,hh,by simp,hh.inner_dets hspan⟩

theorem OrderedPath.insert_ray {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) (z : LiftedRay)
    (huz : u.theta<z.theta) (hzv : z.theta<v.theta) (hspan : v.theta-u.theta≤4) :
    ∃ ys : List LiftedRay, OrderedPath u ys v ∧ z∈ys ∧ (∀ x∈xs,x∈ys) ∧
      RefinedPath u.ray (xs.map LiftedRay.ray) (ys.map LiftedRay.ray) v.ray := by
  induction h with
  | nil u v hd ht =>
    obtain ⟨ys,hy,hyz,hdet⟩ := insert_edge u v z hd huz hzv hspan
    exact ⟨ys,hy,hyz,by simp,RefinedPath.nil _ _ _ hd hy.smooth hdet⟩
  | cons u w v ws hd ht hp ih =>
    rcases lt_trichotomy z.theta w.theta with hlt|heq|hgt
    · obtain ⟨l,hl,hlz,hdet⟩ := insert_edge u w z hd huz hlt (by linarith [hp.end_order])
      refine ⟨l++w::ws,hl.join hp,by simp [hlz],?_,?_⟩
      · intro a ha; simp [ha]
      · simpa using RefinedPath.cons _ _ _ _ _ _ hd hl.smooth hdet hp.self_refinement
    · have he := LiftedRay.eq_of_theta heq
      subst z
      have hpath := OrderedPath.cons _ _ _ _ hd ht hp
      exact ⟨w::ws,hpath,by simp,fun _ ha => ha,hpath.self_refinement⟩
    · obtain ⟨ys,hy,hyz,hm,hr⟩ := ih hgt hzv (by linarith)
      refine ⟨w::ys,OrderedPath.cons _ _ _ _ hd ht hy,by simp [hyz],?_,?_⟩
      · intro a ha; rcases List.mem_cons.mp ha with h|h
        · simp [h]
        · simp [hm a h]
      · exact RefinedPath.cons _ _ _ _ _ [] hd (SmoothPath.nil _ _ hd) (by simp) hr

/-- Given ordered smooth coarse and fine paths with the same endpoints
and all coarse internal rays present in the fine path, the fine path
is a genuine cone-by-cone subdivision of the coarse path. -/
theorem OrderedPath.refinement_of_subset {u v : LiftedRay} {l r : List LiftedRay}
    (hc : OrderedPath u l v) (hf : OrderedPath u r v)
    (hs : ∀ a∈l, a∈r) (hspan : v.theta-u.theta≤4) :
    RefinedPath u.ray (l.map LiftedRay.ray) (r.map LiftedRay.ray) v.ray := by
  induction hc generalizing r with
  | nil u v hd ht =>
    have hs' := lift_gap_of_arc u.primitive v.primitive u.isLift v.isLift ht hspan (by rw [hd];decide)
    exact RefinedPath.nil _ _ _ hd hf.smooth (hf.inner_dets hs')
  | cons u w v ws hd ht hp ih =>
    obtain ⟨a,b,hr⟩ := List.append_of_mem (hs w (by simp))
    subst r
    obtain ⟨ha,hb⟩ := hf.split
    have he := lift_gap_of_arc u.primitive w.primitive u.isLift w.isLift ht
      (by linarith [hp.end_order]) (by rw [hd];decide)
    have hsub : ∀ z∈ws,z∈b := by
      intro z hz
      have hh := hs z (by simp [hz])
      simp only [List.mem_append,List.mem_cons] at hh
      rcases hh with hh|hh|hh
      · have hz' := (ha.inside z hh).2
        have hz'' := (hp.inside z hz).1
        linarith
      · subst z; exact (lt_irrefl _ (hp.inside w hz).1).elim
      · exact hh
    have htail := ih hb hsub (by linarith)
    simpa using RefinedPath.cons _ _ _ _ _ _ hd ha.smooth (ha.inner_dets he) htail

theorem RefinedPath.split_last {u v w : Ray} {l ys : List Ray}
    (h : RefinedPath u (l++[w]) ys v) :
    ∃ r ls : List Ray, ys=r++w::ls ∧ RefinedPath u l r w ∧
      det w v=1 ∧ SmoothPath w ls v ∧ (∀ x∈ls, 0<det w x ∧ 0<det x v) := by
  induction l generalizing u ys with
  | nil =>
    cases h with
    | cons _ _ _ _ _ xs hd hs hm ht =>
      cases ht with
      | nil _ _ ls hd' hs' hm' =>
        exact ⟨xs,_,rfl,RefinedPath.nil _ _ _ hd hs hm,hd',hs',hm'⟩
  | cons x l ih =>
    cases h with
    | cons _ _ _ _ _ xs hd hs hm ht =>
      obtain ⟨r,ls,hr,hp,hd',hs',hm'⟩ := ih ht
      refine ⟨xs++x::r, ls, ?_, RefinedPath.cons _ _ _ _ _ _ hd hs hm hp,hd',hs',hm'⟩
      simp [hr,List.append_assoc]

/-- A smooth refinement of a closed ordered path gives the cyclic
refinement class relation, with the repeated endpoint counted only once. -/
theorem RefinedPath.closed_class {u : Ray} {l r : List Ray} (h : RefinedPath u l r u) :
    RefinementClass (u::l) (u::r) := by
  cases l using List.reverseRecOn with
  | nil =>
    cases h with
    | nil _ _ _ hd _ _ => simp [det_self] at hd
  | append_singleton l w =>
    obtain ⟨rs,ls,hr,hp,hd,hs,hm⟩ := h.split_last
    subst r
    exact refine_closed hp hd hs hm

#print axioms OrderedPath.insert_ray
#print axioms OrderedPath.refinement_of_subset
#print axioms RefinedPath.closed_class
end DouaiRankTwo


