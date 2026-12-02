module
public import IntegerPolytope
@[expose] public section
set_option linter.unusedSimpArgs false
open Set Filter MeasureTheory Metric Topology Finset
open scoped Pointwise
namespace EhrhartCluster
variable {I R J:Type*} [Fintype I] [Fintype R] [Fintype J]
omit [Fintype I] in
theorem roundedPoly_volume (b:I→R→ℤ)(C:I→Set (J→ℝ))(q:ℕ):
    volume.real (roundedPoly b C q)=(q:ℝ)^Fintype.card J*volume.real (mixedHull (fun i=>zcast (b i)) (fun i=>gridHull q (C i))):=stretch_volume q _
noncomputable def normalizedHStar (P:Set ((R→ℝ)×(J→ℝ)))(j:ℕ):ℝ:=
  let d:=Fintype.card R+Fintype.card J
  ehrhartDifference d j (fun m=>(integerCount P m:ℝ))/((d.factorial:ℝ)*volume.real P)
noncomputable def explicitMixedLaw (b:I→R→ℤ)(C:I→Set (J→ℝ))(j:ℕ):ℝ:=
  let d:=Fintype.card R+Fintype.card J
  ehrhartDifference d j (fun m=>mixedSum b C m)/((d.factorial:ℝ)*volume.real (mixedHull (fun i=>zcast (b i)) C))
/-- An entire class of accumulation laws in every fixed dimension, not just
a numerical or simplex case. The witnessing sequence consists entirely of
explicit integral convex hulls with unbounded positive Euclidean volume. -/
theorem constructive_cluster_laws (b:I→R→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))
    (cv:∀i,Convex ℝ (C i))(non:∀i,(C i).Nonempty)
    (vol:0<volume.real (mixedHull (fun i=>zcast (b i)) C))(kpos:0<Fintype.card J):
    (∀n:ℕ,latticePolytope (roundedPoly b C (n+1))) ∧
    Tendsto (fun n:ℕ=>volume.real (roundedPoly b C (n+1))) atTop atTop ∧
    ∀j,Tendsto (fun n:ℕ=>normalizedHStar (roundedPoly b C (n+1)) j) atTop (𝓝 (explicitMixedLaw b C j)):=by
  refine ⟨fun n=>rounded_is_lattice_polytope b C cp (n+1) (by omega),?_,?_⟩
  · have H:Tendsto (fun n:ℕ=>((n:ℝ)+1)^Fintype.card J) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))).atTop_pow₀ (Nat.ne_of_gt kpos)
    simpa only [roundedPoly_volume,Nat.cast_add,Nat.cast_one] using
      H.atTop_mul_pos vol (rounded_volume_limit b C cp cv non)
  · intro j
    apply (semidiscrete_realization_ratio b C cp cv non vol j).congr'
    filter_upwards with n
    simp only [normalizedHStar,roundedPoly_count _ _ (n+1) _ (show 0<n+1 by omega),roundedPoly_volume,Nat.cast_add,Nat.cast_one]
    simp only [one_div,inv_pow,div_eq_mul_inv,mul_inv_rev]
    ring
#print axioms constructive_cluster_laws
end EhrhartCluster
