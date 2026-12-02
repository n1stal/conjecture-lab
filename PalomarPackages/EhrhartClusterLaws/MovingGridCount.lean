module
public import MovingIndicator
@[expose] public section
open Set Filter MeasureTheory Metric Topology
namespace EhrhartCluster
variable {J:Type*} [Fintype J]
theorem voxel_preimage_measurable (q:ℕ)(hq:0<q)(S:Set (J→ℝ)):
    MeasurableSet ((fun x=>gridLift q (gridFloor q x)) ⁻¹' S):=by
  let T:={z:J→ℤ // gridLift q z∈S}
  have E:((fun x=>gridLift q (gridFloor q x)) ⁻¹' S)=
      ⋃z:T,gridFloor q ⁻¹' ({z.val}:Set (J→ℤ)):=by
    ext x;constructor
    · intro h
      exact mem_iUnion.mpr ⟨⟨gridFloor q x,h⟩,rfl⟩
    · intro h
      obtain ⟨z,hz⟩:=mem_iUnion.mp h
      change gridFloor q x=z.val at hz
      change gridLift q (gridFloor q x)∈S
      rw [hz];exact z.property
  rw [E]
  exact MeasurableSet.iUnion fun z=>voxel_set_measurable q hq z.val
/-- Uniform-grid counting for changing arbitrary-dimensional compact convex
sections; in particular this remains valid at rational boundary slices with
nonzero mass, or when the section is empty or lower dimensional. -/
theorem moving_grid_count (C:Set (J→ℝ))(S:ℕ→Set (J→ℝ))(cp:IsCompact C)(cv:Convex ℝ C)
    (cn:∀n,Convex ℝ (S n))(cs:∀n,IsCompact (S n))
    (tr:∀t:ℝ,0<t→∀ᶠ n in atTop,(∀x∈S n,∃y∈C,dist x y≤t)∧
      (∀y∈C,∃x∈S n,dist y x≤t)):
    Tendsto (fun n=>(Nat.card {z:J→ℤ // gridLift (n+1) z∈S n}:ℝ)*
        (1/((n:ℝ)+1))^Fintype.card J) atTop (𝓝 (volume.real C)):=by
  let F:=fun n (x:J→ℝ)=>gridLift (n+1) (gridFloor (n+1) x)
  obtain ⟨R,hR⟩:=cp.isBounded.exists_norm_le
  have B:∀ᶠ n in atTop,F n ⁻¹' S n⊆closedBall (0:J→ℝ) (R+2):=by
    filter_upwards [tr 1 one_pos] with n hn
    intro x hx
    obtain ⟨y,hy,hd⟩:=hn.1 _ hx
    have d:dist x (F n x)≤1:= (floor_grid_near (n+1) (by omega) x).trans
      (by rw [div_le_one (by positivity)];norm_num)
    change dist x 0≤_
    linarith [dist_triangle x (F n x) y,dist_triangle x y 0,hR y hy,dist_zero_right y]
  have front:∀ᵐx:J→ℝ ∂volume,x∉frontier C:=compl_mem_ae_iff.mpr (cv.addHaar_frontier volume)
  have ae:∀ᵐx:J→ℝ ∂volume,∀ᶠ n in atTop,x∈F n ⁻¹' S n ↔ x∈C:=front.mono fun x hx=>
    tracked_indicator C S F cp.isClosed cn (fun n=>(cs n).isClosed) grid_rounding_tendsto tr x hx
  have H:=tendsto_measure_of_ae_tendsto_indicator atTop cp.measurableSet
    (fun n=>voxel_preimage_measurable (n+1) (by omega) (S n)) isClosed_closedBall.measurableSet
    (isCompact_closedBall (0:J→ℝ) (R+2)).measure_ne_top B ae
  have G:=(ENNReal.tendsto_toReal cp.measure_ne_top).comp H
  apply G.congr'
  filter_upwards with n
  simpa only [Nat.cast_add,Nat.cast_one,measureReal_def,Function.comp_apply] using voxel_count (n+1) (by omega) (S n) (cs n)
#print axioms moving_grid_count
end EhrhartCluster
