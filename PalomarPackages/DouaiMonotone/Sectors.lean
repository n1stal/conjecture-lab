module
public import Phase

@[expose] public section
namespace DouaiRankTwo

/-- A useful lifted-interval formulation independent of the wrap position.
The lifted values are the representatives in [base,base+4]. -/
def IsLift (u : Ray) (v : ℝ) : Prop := v=angleKey u ∨ v=angleKey u+4

theorem arc_of_lift_gap {u v : Ray} {s t : ℝ}
    (hu : Primitive u) (hv : Primitive v)
    (hs : IsLift u s) (ht : IsLift v t)
    (hst : s<t) (hspan : t-s<2) : 0<det u v := by
  rw [angle_det (primitive_ne_zero hu) (primitive_ne_zero hv)]
  have hu' := angle_bounds (primitive_ne_zero hu)
  have hv' := angle_bounds (primitive_ne_zero hv)
  unfold Arc
  rcases hs with hs|hs <;> rcases ht with ht|ht <;>
    first | left; constructor <;> linarith | right; linarith

theorem lift_gap_of_arc {u v : Ray} {s t : ℝ}
    (hu : Primitive u) (hv : Primitive v)
    (hs : IsLift u s) (ht : IsLift v t)
    (hst : s<t) (hspan : t-s≤4) (hdet : 0<det u v) :
    t-s<2 := by
  have h := (angle_det (primitive_ne_zero hu) (primitive_ne_zero hv)).mp hdet
  have hu' := angle_bounds (primitive_ne_zero hu)
  have hv' := angle_bounds (primitive_ne_zero hv)
  rcases hs with hs|hs <;> rcases ht with ht|ht <;> rcases h with h|h <;> linarith

/-- Any internal primitive ray of a genuine positively oriented wedge
lies in its corresponding unwrapped lifted angle interval. -/
theorem exists_inner_lift {u v w : Ray} {s t : ℝ}
    (hu : Primitive u) (hv : Primitive v) (hw : Primitive w)
    (hs : IsLift u s) (ht : IsLift v t)
    (hst : s<t) (hspan : t-s<2)
    (huw : 0<det u w) (hwv : 0<det w v) :
    ∃ z : ℝ, IsLift w z ∧ s<z ∧ z<t := by
  have ha := (angle_det (primitive_ne_zero hu) (primitive_ne_zero hw)).mp huw
  have hb := (angle_det (primitive_ne_zero hw) (primitive_ne_zero hv)).mp hwv
  have hv' := angle_bounds (primitive_ne_zero hv)
  have hu' := angle_bounds (primitive_ne_zero hu)
  have hw' := angle_bounds (primitive_ne_zero hw)
  rcases hs with hs|hs <;> rcases ht with ht|ht <;>
    rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    first
    | exact ⟨angleKey w,Or.inl rfl,by linarith,by linarith⟩
    | exact ⟨angleKey w+4,Or.inr rfl,by linarith,by linarith⟩

theorem isLift_injective {u v : Ray} {s : ℝ}
    (hu : Primitive u) (hv : Primitive v)
    (hs : IsLift u s) (ht : IsLift v s) : u=v := by
  apply angleKey_injective hu hv
  have hu' := angle_bounds (primitive_ne_zero hu)
  have hv' := angle_bounds (primitive_ne_zero hv)
  rcases hs with hs|hs <;> rcases ht with ht|ht <;> linarith

/-- For intervals shorter than a half-turn, a positive determinant
fixes the order among lifted keys. -/
theorem lift_order_of_det {u v : Ray} {s t : ℝ}
    (hu : Primitive u) (hv : Primitive v)
    (hs : IsLift u s) (ht : IsLift v t)
    (hlo : -2<t-s) (hhi : t-s<2)
    (hdet : 0<det u v) : s<t := by
  have h := (angle_det (primitive_ne_zero hu) (primitive_ne_zero hv)).mp hdet
  have hu' := angle_bounds (primitive_ne_zero hu)
  have hv' := angle_bounds (primitive_ne_zero hv)
  rcases hs with hs|hs <;> rcases ht with ht|ht <;>
    rcases h with h|h <;> linarith

#print axioms exists_inner_lift
#print axioms lift_order_of_det
end DouaiRankTwo


