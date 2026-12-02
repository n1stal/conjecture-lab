module
public import TorusDeterminant
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
@[expose] public section
open Matrix MeasureTheory Set
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
/-- Physical lattice volume contains exactly one volume unit for every
point of the torus group. No assumption on the boundary of C is needed. -/
theorem physical_real_volume (A:Matrix ι ι ℤ)(hn:A.det≠0)(C:Set (ι→ℝ)):
    volume.real (transformedBody A C)=(Nat.card (annihilator (rowLattice A)):ℝ)*volume.real C:=by
  let R:=A.map (Int.cast:ℤ→ℝ)
  have he:R.det=(A.det:ℝ):=((Int.castRingHom ℝ).map_det A).symm
  have v:=volume.addHaar_image_linearMap R.toLin' C
  have hh: |(A.det:ℝ)|=(A.det.natAbs:ℝ):=by
    calc |(A.det:ℝ)| = ((|A.det|:ℤ):ℝ) := Int.cast_abs.symm
         _ = (A.det.natAbs:ℝ) := by rw [← Int.natCast_natAbs];simp
  change (volume (R.toLin' '' C)).toReal=_
  rw [v,LinearMap.det_toLin',he,hh,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),torus_card_det A hn]
  rfl
#print axioms physical_real_volume
end EhrhartCluster
