module
public import RealizationRatio
@[expose] public section
set_option linter.unusedSimpArgs false
open Set Filter MeasureTheory Metric Topology Finset
open scoped Pointwise
namespace EhrhartCluster
variable {I R J:Type*} [Fintype I] [Fintype R] [Fintype J]
noncomputable def stretch (q:ℝ):((R→ℝ)×(J→ℝ))→ₗ[ℝ]((R→ℝ)×(J→ℝ)):=
  LinearMap.prodMap LinearMap.id (q • LinearMap.id)
theorem stretch_volume (q:ℕ)(K:Set ((R→ℝ)×(J→ℝ))):
    volume.real (stretch q '' K)=(q:ℝ)^Fintype.card J*volume.real K:=by
  let _:Measure.IsAddHaarMeasure (volume:Measure ((R→ℝ)×(J→ℝ))):=by
    rw [Measure.volume_eq_prod];infer_instance
  have H:=volume.addHaar_image_linearMap (stretch (R:=R) (J:=J) q) K
  have D:LinearMap.det (stretch (R:=R) (J:=J) q)=(q:ℝ)^Fintype.card J:=by
    simp [stretch,LinearMap.det_prodMap,LinearMap.det_smul,Module.finrank_pi]
  unfold Measure.real
  rw [H,D,abs_of_nonneg (by positivity),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
omit [Fintype R] [Fintype J] in
theorem stretch_smul_set (q m:ℝ)(K:Set ((R→ℝ)×(J→ℝ))):
    m • (stretch q '' K) = stretch q '' (m • K):=by
  ext x
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨m • z,⟨z,hz,rfl⟩,map_smul (stretch q) _ _⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨stretch q z,⟨z,hz,rfl⟩,(map_smul _ _ _).symm⟩
omit [Fintype R] [Fintype J] in
theorem stretch_lattice_iff (q:ℕ)(hp:0<q)(K:Set ((R→ℝ)×(J→ℝ)))(a:R→ℤ)(z:J→ℤ):
    (zcast a,zcast z)∈stretch q '' K ↔ (zcast a,gridLift q z)∈K:=by
  have nz:(q:ℝ)≠0:=by positivity
  have out:stretch q (zcast a,gridLift q z)=(zcast a,zcast z):=by
    refine Prod.ext ?_ ?_
    · rfl
    funext i
    change (q:ℝ)*((z i:ℝ)/q)=(z i:ℝ)
    field_simp
  constructor
  · rintro ⟨p,hp',he⟩
    have ep:p=(zcast a,gridLift q z):=by
      have hh:=he.trans out.symm
      refine Prod.ext ?_ ?_
      · have ef:=congrArg Prod.fst hh
        exact ef
      funext i
      have eq:=congrFun (congrArg Prod.snd hh) i
      exact mul_left_cancel₀ nz eq
    simpa [←ep] using hp'
  · intro h
    exact ⟨_,h,out⟩
noncomputable def roundedPoly (b:I→R→ℤ)(C:I→Set (J→ℝ))(q:ℕ):Set ((R→ℝ)×(J→ℝ)):=
  stretch q '' mixedHull (fun i=>zcast (b i)) (fun i=>gridHull q (C i))
noncomputable def integerCount (P:Set ((R→ℝ)×(J→ℝ)))(m:ℕ):ℕ:=
   Nat.card {p:(R→ℤ)×(J→ℤ) // (zcast p.1,zcast p.2)∈(m:ℝ) • P}
omit [Fintype I] in
theorem roundedPoly_count (b:I→R→ℤ)(C:I→Set (J→ℝ))(q m:ℕ)(hq:0<q):
    integerCount (roundedPoly b C q) m=roundedCount b C q m:=by
  unfold integerCount roundedPoly roundedCount
  rw [stretch_smul_set]
  congr 1
  apply congrArg Subtype
  funext p
  exact propext (stretch_lattice_iff q hq _ _ _)
#print axioms stretch_volume
#print axioms roundedPoly_count
end EhrhartCluster
