module
public import Cycle

@[expose] public section
namespace DouaiRankTwo
open RefinementClass

theorem SmoothPath.join {u v a : Ray} {l r : List Ray}
    (hl : SmoothPath u l a) (hr : SmoothPath a r v) : SmoothPath u (l++a::r) v := by
  induction hl with
  | nil u a hd => exact SmoothPath.cons _ _ _ _ hd hr
  | cons u w a ws hd ht ih => exact SmoothPath.cons _ _ _ _ hd (ih hr)

theorem RefinementClass.rotate_prefix (l r : List Ray) : RefinementClass (l++r) (r++l) := by
  induction l generalizing r with
  | nil => simpa using RefinementClass.refl r
  | cons a l ih =>
    refine (RefinementClass.rotate a (l++r)).trans ?_
    simpa only [List.append_assoc,List.singleton_append] using ih (r++[a])

theorem RefinementClass.refine_at (l r xs : List Ray) (u v : Ray)
    (hd : det u v=1) (hrest : SmoothPath v (r++l) u)
    (hnew : SmoothPath u xs v)
    (hm : ∀ x∈xs, 0<det u x ∧ 0<det x v) :
    RefinementClass (l++u::v::r) (l++u::xs++v::r) := by
  have h1 := RefinementClass.rotate_prefix l (u::v::r)
  have h2 := RefinementClass.refine u v (r++l) xs hd hrest hnew hm
  have h3 := (RefinementClass.rotate_prefix l (u::xs++v::r)).symm
  exact h1.trans (h2.trans (by simpa only [List.append_assoc,List.cons_append] using h3))

/-- Simultaneous refinements of an open chain, one legitimate fine chain
for each coarse edge. This inductive relation records exact list equality,
not an assumption that the curvature invariant holds. -/
inductive RefinedPath : Ray → List Ray → List Ray → Ray → Prop
  | nil (u v : Ray) (xs : List Ray) :
      det u v=1 → SmoothPath u xs v →
      (∀ x∈xs, 0<det u x ∧ 0<det x v) →
      RefinedPath u [] xs v
  | cons (u w v : Ray) (l r xs : List Ray) :
      det u w=1 → SmoothPath u xs w →
      (∀ x∈xs, 0<det u x ∧ 0<det x w) →
      RefinedPath w l r v →
      RefinedPath u (w::l) (xs++w::r) v

theorem RefinedPath.coarse_path {u v : Ray} {l r : List Ray} (h : RefinedPath u l r v) :
    SmoothPath u l v := by
  induction h with
  | nil u v xs hd _ _ => exact SmoothPath.nil _ _ hd
  | cons u w v l r xs hd _ _ _ ih => exact SmoothPath.cons _ _ _ _ hd ih

theorem RefinedPath.fine_path {u v : Ray} {l r : List Ray} (h : RefinedPath u l r v) :
    SmoothPath u r v := by
  induction h with
  | nil u v xs hd hs hm => exact hs
  | cons u w v l r xs hd hs hm ht ih => exact hs.join ih

private theorem RefinedPath.refine_open {u v : Ray} {l r : List Ray}
    (h : RefinedPath u l r v) (tail : List Ray)
    (hrest : SmoothPath v tail u) :
    RefinementClass (u::l++v::tail) (u::r++v::tail) := by
  induction h generalizing tail with
  | nil u v xs hd hs hm =>
    exact RefinementClass.refine u v tail xs hd hrest hs hm
  | cons u w v l r xs hd hs hm ht ih =>
    have hcw : SmoothPath w (l++v::tail) u := ht.coarse_path.join hrest
    have ha := RefinementClass.refine u w (l++v::tail) xs hd hcw hs hm
    have hrest' : SmoothPath v (tail++u::xs) w := hrest.join hs
    have hb := ih (tail++u::xs) hrest'
    have hrl := RefinementClass.rotate_prefix (u::xs) (w::l++v::tail)
    have hrr := (RefinementClass.rotate_prefix (u::xs) (w::r++v::tail)).symm
    have he : RefinementClass (u::xs++w::l++v::tail) (u::xs++w::r++v::tail) := by
      have hrla : RefinementClass (u::xs++w::l++v::tail) (w::l++v::(tail++u::xs)) := by
        simpa only [List.cons_append,List.append_assoc] using hrl
      have hrra : RefinementClass (w::r++v::(tail++u::xs)) (u::xs++w::r++v::tail) := by
        simpa only [List.cons_append,List.append_assoc] using hrr
      exact hrla.trans (hb.trans hrra)
    exact ha.trans (by simpa only [List.append_assoc,List.cons_append] using he)

/-- Cyclic refinement of an anchored complete sequence. The final edge
closing the fan is refined as well, but separately to avoid duplicating
the anchor. -/
theorem refine_closed {u v : Ray} {l r ls : List Ray}
    (hp : RefinedPath u l r v)
    (hvu : det v u=1)
    (hf : SmoothPath v ls u)
    (hm : ∀ x∈ls, 0<det v x ∧ 0<det x u) :
    RefinementClass (u::l++[v]) (u::r++v::ls) := by
  have h1 := hp.refine_open [] (SmoothPath.nil v u hvu)
  have h2 := RefinementClass.rotate_prefix (u::r) [v]
  have h3 := RefinementClass.refine v u r ls hvu hp.fine_path hf hm
  have h4 := (RefinementClass.rotate_prefix (u::r) (v::ls)).symm
  exact h1.trans (by
    simpa only [List.append_nil,List.cons_append,List.append_assoc,List.singleton_append] using
      h2.trans (h3.trans (by simpa only [List.append_assoc,List.cons_append] using h4)))

/-- If an actual smooth cycle and the square fan admit a common smooth
edge-by-edge refinement, their relation sums differ only by the ray
counts. This is the algebraic endpoint of the common refinement argument. -/
theorem rank_two_identity_of_common {xs common : List Ray}
    (h : RefinementClass xs common) (h' : RefinementClass squareFan common) :
    cycleCurvature xs = 3*(xs.length : ℤ)-12 :=
  rank_two_identity_of_refinement (h.trans h'.symm)

#print axioms RefinedPath.refine_open
#print axioms refine_closed
end DouaiRankTwo


