module
public import VoxelExact
public import InteriorTracking
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Integral.Indicator
@[expose] public section
open Set Filter MeasureTheory Metric Topology
namespace EhrhartCluster
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Indicators of lattice voxels over moving convex sets stabilize off the
boundary, even when the limit is lower dimensional. -/
theorem tracked_indicator (C:Set E)(S:ℕ→Set E)(F:ℕ→E→E)(cl:IsClosed C)
    (cn:∀n,Convex ℝ (S n))(cls:∀n,IsClosed (S n))
    (near:∀x, Tendsto (fun n=>F n x) atTop (𝓝 x))
    (tr:∀t:ℝ,0<t→∀ᶠ n in atTop,(∀x∈S n,∃y∈C,dist x y≤t)∧
      (∀y∈C,∃x∈S n,dist y x≤t)) (x:E)(h:x∉frontier C):
    ∀ᶠ n in atTop,F n x∈S n ↔ x∈C:=by
  by_cases hx:x∈C
  · have hi:x∈interior C:=by
      by_contra hn
      apply h
      exact ⟨cl.closure_eq.symm ▸ hx,hn⟩
    obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    have ev:∀ᶠ n in atTop,dist (F n x) x<r/4:=(Metric.tendsto_nhds.mp (near x)) _ (by positivity)
    filter_upwards [ev,tr (r/4) (by positivity)] with n en tn
    refine iff_of_true (ball_tracking_center _ (cn n) (cls n) _ (r/4) (by positivity) ?_) hx
    intro y hy
    apply tn.2 y
    apply sub
    change dist y x<r
    have H:dist y (F n x)≤2*(r/4):=hy
    linarith [dist_triangle y (F n x) x]
  · obtain ⟨r,hr,sub⟩:=Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds hx)
    have ev:∀ᶠ n in atTop,dist (F n x) x<r/4:=(Metric.tendsto_nhds.mp (near x)) _ (by positivity)
    filter_upwards [ev,tr (r/4) (by positivity)] with n en tn
    refine iff_of_false ?_ hx
    intro hp
    obtain ⟨y,hy,hd⟩:=tn.1 _ hp
    apply (sub (a:=y) ?_) hy
    change dist y x<r
    rw [dist_comm] at hd
    linarith [dist_triangle y (F n x) x]
variable {J:Type*} [Fintype J]
theorem grid_rounding_tendsto (x:J→ℝ):
    Tendsto (fun n:ℕ=>gridLift (n+1) (gridFloor (n+1) x)) atTop (𝓝 x):=by
  apply Metric.tendsto_nhds.mpr
  intro t ht
  have H := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const ht)
  filter_upwards [H] with n hn
  rw [dist_comm]
  apply (floor_grid_near (n+1) (by omega) x).trans_lt
  simpa only [Nat.cast_add,Nat.cast_one] using hn
#print axioms tracked_indicator
#print axioms grid_rounding_tendsto
end EhrhartCluster
