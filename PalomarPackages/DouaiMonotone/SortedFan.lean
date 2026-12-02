module
public import Complete

@[expose] public section
namespace DouaiRankTwo

abbrev PrimitiveRay := {u : Ray // Primitive u}

noncomputable def normalLift (u : PrimitiveRay) : LiftedRay :=
  ⟨u.val,angleKey u.val,u.property,Or.inl rfl⟩

/-- Open chains with strict increasing ordinary keys. Their lifted
representation is obtained without any choices of angles. -/
theorem ordered_of_smooth {u v : PrimitiveRay} {xs : List PrimitiveRay}
    (h : SmoothPath u.val (xs.map Subtype.val) v.val)
    (hkeys : (u::xs++[v]).Pairwise (fun a b : PrimitiveRay=>angleKey a.val<angleKey b.val)) :
    OrderedPath (normalLift u) (xs.map normalLift) (normalLift v) := by
  induction xs generalizing u with
  | nil =>
    cases h with
    | nil _ _ hd =>
      exact OrderedPath.nil (normalLift u) (normalLift v) hd ((List.pairwise_cons.mp hkeys).1 v (by simp))
  | cons w ws ih =>
    cases h with
    | cons _ _ _ _ hd hs =>
      have h' := List.pairwise_cons.mp hkeys
      exact OrderedPath.cons _ _ _ _ hd (h'.1 _ (by simp)) (ih hs h'.2)

/-- A cyclic sequence of primitive lattice rays in strictly increasing
angle, with the last adjacent pair closing at the first ray, determines
an ordered one-winding path. -/
theorem ordered_cycle {u : PrimitiveRay} {xs : List PrimitiveRay}
    (h : SmoothPath u.val (xs.map Subtype.val) u.val)
    (hkeys : (u::xs).Pairwise (fun a b : PrimitiveRay=>angleKey a.val<angleKey b.val)) :
    OrderedPath (normalLift u) (xs.map normalLift) (shift4 (normalLift u)) := by
  have hu4 := (angle_bounds (primitive_ne_zero u.property)).2
  have hu0 := (angle_bounds (primitive_ne_zero u.property)).1
  have endpoint : ∀ v : PrimitiveRay, (normalLift v).theta < (shift4 (normalLift u)).theta := by
    intro v
    have hv4 := (angle_bounds (primitive_ne_zero v.property)).2
    rw [shift4_theta hu4]
    change angleKey v.val < angleKey u.val+4
    linarith
  have gen : ∀ (v:PrimitiveRay) (l:List PrimitiveRay),
      SmoothPath v.val (l.map Subtype.val) u.val →
      (v::l).Pairwise (fun a b : PrimitiveRay=>angleKey a.val<angleKey b.val) →
      OrderedPath (normalLift v) (l.map normalLift) (shift4 (normalLift u)) := by
    intro v l
    induction l generalizing v with
    | nil =>
      intro hs hk
      cases hs with
      | nil _ _ hd =>
        exact OrderedPath.nil _ _ (by simpa [shift4_ray,normalLift] using hd) (endpoint v)
    | cons w ws ih =>
      intro hs hk
      cases hs with
      | cons _ _ _ _ hd ht =>
        have hh := List.pairwise_cons.mp hk
        exact OrderedPath.cons _ _ _ _ hd (hh.1 w (by simp)) (ih w ht hh.2)
  exact gen u xs h hkeys

theorem rank_two_sorted_identity (u : PrimitiveRay) (xs : List PrimitiveRay)
    (h : SmoothPath u.val (xs.map Subtype.val) u.val)
    (hkeys : (u::xs).Pairwise (fun a b : PrimitiveRay=>angleKey a.val<angleKey b.val)) :
    cycleCurvature (u.val::xs.map Subtype.val)=3*((xs.length+1):ℤ)-12 := by
  have hh := ordered_cycle h hkeys
  have hi := complete_ordered_fan_identity (normalLift u)
    (angle_bounds (primitive_ne_zero u.property)).2 (xs.map normalLift) hh
  simpa [List.map_map,Function.comp_def,normalLift] using hi

#print axioms rank_two_sorted_identity
end DouaiRankTwo


