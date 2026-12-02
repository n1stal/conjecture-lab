module
public import IntervalSum
@[expose] public section
open Set Finset MeasureTheory EhrhartCluster
open scoped Pointwise
namespace BraunQuestion
variable {R J:Type*} [Fintype R] [Fintype J] {d:ℕ}
variable (e:(R⊕J)≃Fin d)
def unpackLinear:(Fin d→ℝ)→ₗ[ℝ]((R→ℝ)×(J→ℝ)) where
  toFun:=unpack e
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
omit [Fintype R] [Fintype J] in
theorem unpack_cast (v:Fin d→ℤ):zpair (unpack e v)=unpack e (castPoint v):=rfl
theorem unpack_poly (V:Finset (Fin d→ℤ)):latticePolytope (unpack e '' vertexHull V):=by
  classical
  refine ⟨V.image (unpack e),?_⟩
  rw [Finset.coe_image,Set.image_image]
  change (unpackLinear e) '' convexHull ℝ _=_
  rw [LinearMap.image_convexHull,Set.image_image]
  congr 1
omit [Fintype R] [Fintype J] in
theorem pack_unpack_image (P:Set (Fin d→ℝ)):
    pack e '' (unpack e '' P)=P:=by
  rw [Set.image_image]
  simp only [pack_unpack,Set.image_id']
theorem unpack_volume (P:Set (Fin d→ℝ)):volume.real (unpack e '' P)=volume.real P:=by
  rw [←pack_volume e (unpack e '' P),pack_unpack_image]
omit [Fintype R] [Fintype J] in
theorem unpack_counts (P:Set (Fin d→ℝ))(m:ℕ):
    integerCount (unpack e '' P) m=Nat.card (latticePoints ((m:ℝ) • P)) :=by
  rw [←pack_counts e (unpack e '' P),pack_unpack_image]
end BraunQuestion
