module
public import Axes

@[expose] public section
namespace DouaiRankTwo

/-- The quarter-axis square fan can be refined and rotated so that any
chosen primitive ray is its start. Lifted theta runs one full turn from
the chosen ray. -/
theorem square_with_anchor (a : LiftedRay) (ha : a.theta<4) :
    ∃ ys : List LiftedRay, OrderedPath a ys (shift4 a) ∧
      RefinementClass squareFan (a.ray::ys.map LiftedRay.ray) := by
  let p := phaseOf a.ray (primitive_ne_zero a.primitive)
  let q := p.q.val
  have hq : q<4 := p.q.isLt
  have hkey : a.theta=p.key := by
    rw [theta_eq_key ha,angleKey,dite_eq_right (primitive_ne_zero a.primitive)]
  have hfrac := p.frac_bounds
  have hlow : (q:ℝ)≤a.theta := by unfold Phase.key at hkey; linarith
  have hhigh : a.theta<(q:ℝ)+1 := by unfold Phase.key at hkey; linarith
  let lo := axisAt q (by omega)
  let hi := axisAt (q+1) (by omega)
  let mid := axisAt (q+2) (by omega)
  let tail := axisAt (q+3) (by omega)
  let last := axisAt (q+4) (by omega)
  have hlo : lo.theta=(q:ℝ) := rfl
  have hhi : hi.theta=(q:ℝ)+1 := by simp [hi,axisAt_theta]
  have hlast : last.ray=lo.ray := axis_period q
  have hlo4 : shift4 lo=last := shift_axis q hq
  have hbase : OrderedPath lo [hi,mid,tail] last := square_cycle_path q hq
  have hbaseClass : RefinementClass squareFan [lo.ray,hi.ray,mid.ray,tail.ray] :=
    square_rotation q hq
  by_cases he : a.theta=lo.theta
  · have hea := LiftedRay.eq_of_theta he
    rw [hea,hlo4]
    exact ⟨[hi,mid,tail],hbase,hbaseClass⟩
  · have hla : lo.theta<a.theta := by rw [hlo] at he ⊢; exact lt_of_le_of_ne hlow (Ne.symm he)
    have hah : a.theta<hi.theta := by rw [hhi];exact hhigh
    obtain ⟨l,hl⟩ := resolve_lifted lo a hla (by linarith [hlo,hhigh])
    obtain ⟨r,hr⟩ := resolve_lifted a hi hah (by linarith [hlo,hhi])
    have hfront : OrderedPath lo (l++a::r) hi := hl.join hr
    have htail : OrderedPath hi [mid,tail] last := (axis_path (q+1) (by omega)).join
      ((axis_path (q+2) (by omega)).join (axis_path (q+3) (by omega)))
    have hrest : SmoothPath hi.ray [mid.ray,tail.ray] lo.ray := by
      rw [← hlast]
      exact htail.smooth
    have class1 := RefinementClass.refine lo.ray hi.ray [mid.ray,tail.ray]
      ((l++a::r).map LiftedRay.ray) (axis_det q) hrest hfront.smooth
      (hfront.inner_dets (by linarith [hlo,hhi]))
    have class2 : RefinementClass squareFan
      ((lo.ray::l.map LiftedRay.ray)++(a.ray::r.map LiftedRay.ray++[hi.ray,mid.ray,tail.ray])) := by
      exact hbaseClass.trans (by simpa [List.append_assoc] using class1)
    have class3 := class2.trans (RefinementClass.rotate_prefix
      (lo.ray::l.map LiftedRay.ray) (a.ray::r.map LiftedRay.ray++[hi.ray,mid.ray,tail.ray]))
    have hback := hl.shift4 ha
    rw [hlo4] at hback
    have hlong := (hr.join htail).join hback
    refine ⟨(r++hi::[mid,tail])++last::l.map shift4,hlong,?_⟩
    simpa [List.map_map,Function.comp_def,shift4_ray,hlast,List.append_assoc] using class3

/-- Insert a finite list of target primitive lifted rays, preserving
the actual refinement relation and all original rays. -/
theorem OrderedPath.insert_all {u v : LiftedRay} {xs : List LiftedRay}
    (h : OrderedPath u xs v) (targets : List LiftedRay)
    (hsp : v.theta-u.theta≤4)
    (ht : ∀ z∈targets,u.theta<z.theta ∧ z.theta<v.theta) :
    ∃ ys : List LiftedRay, OrderedPath u ys v ∧
      (∀ z∈targets,z∈ys) ∧ (∀ z∈xs,z∈ys) ∧
      (u.ray=v.ray → RefinementClass (u.ray::xs.map LiftedRay.ray) (u.ray::ys.map LiftedRay.ray)) := by
  induction targets generalizing xs with
  | nil =>
    exact ⟨xs,h,by simp,fun _ hz=>hz,fun _=>RefinementClass.refl _⟩
  | cons z zs ih =>
    have hins := ht z (by simp)
    obtain ⟨rr,hrr,hmem,hold,href⟩ := h.insert_ray z hins.1 hins.2 hsp
    obtain ⟨ys,hy,hnew,hprev,hcl⟩ := ih hrr (fun t hh=>ht t (by simp [hh]))
    refine ⟨ys,hy,?_,fun t hh=>hprev _ (hold _ hh),?_⟩
    · intro t hh
      rcases List.mem_cons.mp hh with hh|hh
      · subst t; exact hprev _ hmem
      · exact hnew _ hh
    · intro he
      rw [← he] at href
      exact href.closed_class.trans (hcl he)

/-- Full common-refinement connectivity, for the exact finite ordered
rank-two fan representation: an ordered smooth ray path going once
around the circle and closing at the start ray lifted by four. -/
theorem complete_ordered_fan_identity (u : LiftedRay) (hlo : u.theta<4)
    (xs : List LiftedRay) (h : OrderedPath u xs (shift4 u)) :
    cycleCurvature (u.ray::xs.map LiftedRay.ray) =
      3*((xs.length+1):ℤ)-12 := by
  obtain ⟨ys,hy,hclass⟩ := square_with_anchor u hlo
  have hspan : (shift4 u).theta-u.theta≤4 := by rw [shift4_theta hlo]; linarith
  obtain ⟨zs,hz,hmem,_,hc⟩ := h.insert_all ys hspan hy.inside
  have href := hy.refinement_of_subset hz hmem hspan
  rw [shift4_ray] at href
  have hcomm := hclass.trans href.closed_class
  have htarget := hc (shift4_ray u).symm
  have hre := rank_two_identity_of_common htarget hcomm
  simpa using hre

#print axioms square_with_anchor
#print axioms complete_ordered_fan_identity
end DouaiRankTwo


