module
public import LayerBlaschke
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Algebra.Order.Floor.Ring
@[expose] public section
open Set Metric
namespace EhrhartCluster
variable {J:Type*} [Fintype J]
noncomputable def gridFloor (q:ℕ)(x:J→ℝ):J→ℤ:=fun j=>⌊(q:ℝ)*x j⌋
noncomputable def gridLift (q:ℕ)(z:J→ℤ):J→ℝ:=fun j=>(z j:ℝ)/(q:ℝ)
theorem floor_grid_near (q:ℕ)(hq:0<q)(x:J→ℝ):
    dist x (gridLift q (gridFloor q x))≤1/(q:ℝ):=by
  have hp:(0:ℝ)<q:=by exact_mod_cast hq
  apply (dist_pi_le_iff (by positivity)).mpr
  intro j
  change |x j-(⌊(q:ℝ)*x j⌋:ℝ)/(q:ℝ)|≤1/(q:ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa only [mul_comm] using Int.floor_le ((q:ℝ)*x j))))]
  rw [sub_div',div_le_div_iff_of_pos_right hp]
  exact (sub_le_iff_le_add.mpr (by linarith only [Int.lt_floor_add_one ((q:ℝ)*x j),mul_comm (x j) (q:ℝ)]))
  exact hp.ne'
theorem integer_floor_image_finite (q:ℕ)(C:Set (J→ℝ))(hc:IsCompact C):(gridFloor q '' C).Finite:=by
  classical
  obtain ⟨R,hR⟩:=hc.isBounded.exists_norm_le
  refine (Set.Finite.pi fun _:J=>Set.finite_Icc ⌊(q:ℝ)*(-R)⌋ ⌊(q:ℝ)*R⌋).subset ?_
  rintro z ⟨x,hx,rfl⟩ j _
  have B:|x j|≤R:=(norm_le_pi_norm x j).trans (hR x hx)
  obtain ⟨l,h⟩:=abs_le.mp B
  exact ⟨Int.floor_mono (mul_le_mul_of_nonneg_left l (by positivity)),Int.floor_mono (mul_le_mul_of_nonneg_left h (by positivity))⟩
noncomputable def gridHull (q:ℕ)(C:Set (J→ℝ)):Set (J→ℝ):=convexHull ℝ (gridLift q '' (gridFloor q '' C))
theorem gridHull_properties (q:ℕ)(hq:0<q)(C:Set (J→ℝ))(cp:IsCompact C)(cv:Convex ℝ C)(ne:C.Nonempty):
    (gridHull q C).Nonempty ∧ IsCompact (gridHull q C) ∧ Convex ℝ (gridHull q C) ∧
      (∀x∈C,∃y∈gridHull q C,dist x y≤1/(q:ℝ)) ∧
      (∀y∈gridHull q C,∃x∈C,dist y x≤1/(q:ℝ)):=by
  have hp:(0:ℝ)<q:=by exact_mod_cast hq
  refine ⟨((ne.image _).image _).mono (subset_convexHull ℝ _),
    ((integer_floor_image_finite q C cp).image _).isCompact_convexHull ℝ,convex_convexHull ℝ _,?_,?_⟩
  · intro x hx
    exact ⟨_,subset_convexHull ℝ _ ⟨_,⟨x,hx,rfl⟩,rfl⟩,floor_grid_near q hq x⟩
  · intro y hy
    have H:gridHull q C⊆cthickening (1/(q:ℝ)) C:=by
      apply convexHull_min _ (cv.cthickening _)
      rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
      exact mem_cthickening_of_dist_le _ x _ C hx (by rw [dist_comm];exact floor_grid_near q hq x)
    have h:=H hy
    rw [cp.cthickening_eq_biUnion_closedBall (by positivity)] at h
    obtain ⟨x,hx,ds⟩:=Set.mem_iUnion₂.mp h
    exact ⟨x,hx,ds⟩
#print axioms gridHull_properties
end EhrhartCluster
