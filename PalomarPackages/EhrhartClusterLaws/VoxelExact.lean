module
public import FibreGridRealization
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Set.Card
@[expose] public section
open Set MeasureTheory Finset
namespace EhrhartCluster
variable {J:Type*} [Fintype J]
omit [Fintype J] in
theorem floor_lift (q:ℕ)(hq:0<q)(z:J→ℤ):gridFloor q (gridLift q z)=z:=by
  ext i
  change ⌊(q:ℝ)*((z i:ℝ)/q)⌋=z i
  rw [show (q:ℝ)*((z i:ℝ)/q)=(z i:ℝ) by field_simp]
  simp
omit [Fintype J] in
theorem voxel_eq (q:ℕ)(hq:0<q)(z:J→ℤ):
    gridFloor q ⁻¹' ({z}:Set (J→ℤ)) =
     Set.pi Set.univ (fun j=>Ico ((z j:ℝ)/q) (((z j:ℝ)+1)/q)):=by
  have hp:(0:ℝ)<q:=by exact_mod_cast hq
  ext x
  simp only [Set.mem_preimage,Set.mem_singleton_iff,funext_iff,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Ico]
  change (∀i,⌊(q:ℝ)*x i⌋=z i)↔_
  simp only [Int.floor_eq_iff,div_le_iff₀ hp,lt_div_iff₀ hp,mul_comm (q:ℝ)]
theorem voxel_set_measurable (q:ℕ)(hq:0<q)(z:J→ℤ):MeasurableSet (gridFloor q ⁻¹' ({z}:Set (J→ℤ))):=by
  rw [voxel_eq q hq]
  exact MeasurableSet.pi Set.countable_univ fun _ _=>measurableSet_Ico
theorem voxel_lattice_volume (q:ℕ)(hq:0<q)(z:J→ℤ):
    volume (gridFloor q ⁻¹' ({z}:Set (J→ℤ)))=
    ENNReal.ofReal ((1/(q:ℝ))^Fintype.card J):=by
  rw [voxel_eq q hq,Real.volume_pi_Ico]
  simp only [add_div,add_sub_cancel_left,Finset.prod_const,Finset.card_univ,ENNReal.ofReal_pow (show 0≤1/(q:ℝ) by positivity)]
theorem voxel_count (q:ℕ)(hq:0<q)(C:Set (J→ℝ))(hc:IsCompact C):
    volume.real ((fun x=>gridLift q (gridFloor q x)) ⁻¹' C)=
      (Nat.card {z:J→ℤ // gridLift q z∈C}:ℝ)*(1/(q:ℝ))^Fintype.card J:=by
  classical
  let Z:Set (J→ℤ):=gridLift q ⁻¹' C
  have zf:Z.Finite:=(integer_floor_image_finite q C hc).subset (fun z hz=>⟨gridLift q z,hz,floor_lift q hq z⟩)
  let t:=zf.toFinset
  have E:(fun x=>gridLift q (gridFloor q x)) ⁻¹' C=gridFloor q ⁻¹' (↑t:Set (J→ℤ)):=by
    simp [t,Z]
    rfl
  rw [E,←sum_measureReal_preimage_singleton _ (fun z _=>voxel_set_measurable q hq z)
    (fun z _=>by rw [voxel_lattice_volume q hq];exact ENNReal.ofReal_ne_top)]
  simp only [measureReal_def,voxel_lattice_volume q hq,ENNReal.toReal_ofReal (show 0≤(1/(q:ℝ))^Fintype.card J by positivity),
    Finset.sum_const, nsmul_eq_mul]
  congr 2
  exact_mod_cast (Set.ncard_eq_toFinset_card Z zf).symm
#print axioms voxel_count
end EhrhartCluster
