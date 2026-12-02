module
public import Resolve

@[expose] public section
namespace DouaiRankTwo

def coordinates (u v z : Ray) : Ray := (det z v,det u z)

theorem coordinates_det (u v z w : Ray) :
    det (coordinates u v z) (coordinates u v w) = det u v*det z w := by
  simp [det,coordinates]; ring

theorem coordinates_east {u v : Ray} (h : det u v=1) : coordinates u v u=east := by
  simp [coordinates,det_self,h,east]

theorem coordinates_north {u v : Ray} (h : det u v=1) : coordinates u v v=north := by
  simp [coordinates,det_self,h,north]

/-- Every raw smooth path within a determinant-one cone maps to a standard
quadrant chain. -/
theorem SmoothPath.to_chain {u v : Ray} {xs : List Ray} (h : SmoothPath u xs v)
    (f : Ray→Ray) (h0 : Nonnegative (f u)) (h1 : Nonnegative (f v))
    (hm : ∀ x∈xs, Nonnegative (f x)) (hd : ∀ a b, det (f a) (f b)=det a b) :
    Chain (f u) (xs.map f) (f v) := by
  induction h with
  | nil u v he => exact Chain.nil _ _ h0 h1 ((hd u v).trans he)
  | cons u w v ws he ht ih =>
    exact Chain.cons _ _ _ _ h0 ((hd u w).trans he)
      (ih (hm _ (by simp)) h1 (fun a ha => hm a (by simp [ha])))

/-- Coordinate-invariant local relation formula for refinements of any
determinant-one cone. The corrections at initial and terminal rays are
det(next,v) and det(u,prev) respectively. -/
theorem smooth_cone_curvature {u v : Ray} {xs : List Ray}
    (hd : det u v=1) (h : SmoothPath u xs v)
    (hm : ∀ x∈xs, 0<det u x ∧ 0<det x v) :
    det (xs.headD v) v + det u (xs.getLastD u) + curvature u xs v =
      3*(xs.length : ℤ) := by
  let f := coordinates u v
  have hd' : ∀ a b, det (f a) (f b)=det a b := by
    intro a b; rw [coordinates_det,hd,one_mul]
  have h0 : f u=east := coordinates_east hd
  have h1 : f v=north := coordinates_north hd
  have hh := h.to_chain f
    (by rw [h0]; norm_num [Nonnegative,east])
    (by rw [h1]; norm_num [Nonnegative,north])
    (fun x hx => ⟨(hm x hx).2.le,(hm x hx).1.le⟩) hd'
  rw [h0,h1] at hh
  have he := hh.curvature_identity
  have hfirst : firstShift (xs.map f)=det (xs.headD v) v := by
    have e : (xs.map f).headD (f v)=f (xs.headD v) := by cases xs <;> rfl
    simpa only [h1,firstShift,coordinates,f] using congrArg Prod.fst e
  have hlast : lastShift (xs.map f)=det u (xs.getLastD u) := by
    have helper : ∀ ys : List Ray, (ys.map f).getLastD (f u)=f (ys.getLastD u) := by
      intro ys
      induction ys with
      | nil => rfl
      | cons w ws ih => cases ws <;> simp_all
    have e := helper xs
    simpa only [h0,lastShift,coordinates,f] using congrArg Prod.snd e
  have hc := curvature_map f hd' u v xs
  rw [h0,h1] at hc
  rw [hfirst,hlast,hc,List.length_map] at he
  exact he

/-- Endpoint insertion effect on relation coefficient. -/
theorem initial_correction {a u v w : Ray}
    (hau : det a u=1) (huv : det u v=1) (huw : det u w=1) :
    det a w = det a v+det w v := by
  have h := det_plucker a u w v
  rw [huv,hau,huw,one_mul,mul_one] at h
  omega

theorem terminal_correction {u v b w : Ray}
    (huv : det u v=1) (hvb : det v b=1) (hwv : det w v=1) :
    det w b = det u b + det u w := by
  have h := det_plucker u w v b
  rw [huv,hvb,hwv,one_mul,mul_one] at h
  omega

#print axioms smooth_cone_curvature
#print axioms initial_correction
#print axioms terminal_correction
end DouaiRankTwo


