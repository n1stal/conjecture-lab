module
public import BaseLayerCount
@[expose] public section
open Set Filter MeasureTheory Metric Topology Finset
open scoped Pointwise
namespace EhrhartCluster
variable {I R J:Type*} [Fintype I] [Fintype R] [Fintype J]
noncomputable def mixedSum (b:I→R→ℤ)(C:I→Set (J→ℝ))(m:ℝ):ℝ:=
  ∑a∈baseIndices b m,volume.real {x:J→ℝ|(zcast a,x)∈m • mixedHull (fun i=>zcast (b i)) C}
noncomputable def roundedCount (b:I→R→ℤ)(C:I→Set (J→ℝ))(q:ℕ)(m:ℝ):ℕ:=
   Nat.card {p:(R→ℤ)×(J→ℤ) // (zcast p.1,gridLift q p.2)∈
      m • mixedHull (fun i=>zcast (b i)) (fun i=>gridHull q (C i))}
/-- Constructive semidiscrete count limit in ALL finite transverse and
continuous dimensions simultaneously. No hypothesis about generic position,
boundary lattice points, or explicit rate is imposed. -/
theorem semidiscrete_realization_count (b:I→R→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))
    (cv:∀i,Convex ℝ (C i))(non:∀i,(C i).Nonempty)(m:ℝ)(hm:0≤m):
    Tendsto (fun n:ℕ=>(roundedCount b C (n+1) m:ℝ)*(1/((n:ℝ)+1))^Fintype.card J)
      atTop (𝓝 (mixedSum b C m)):=by
  let Q:=fun a n=>(Nat.card {z:J→ℤ // (zcast a,gridLift (n+1) z)∈
      m • mixedHull (fun i=>zcast (b i)) (fun i=>gridHull (n+1) (C i))}:ℝ)*(1/((n:ℝ)+1))^Fintype.card J
  have H:Tendsto (fun n:ℕ=>∑a∈baseIndices b m,Q a n) atTop (𝓝 (mixedSum b C m)):=
    tendsto_finsetSum _ (fun a _=> rounded_slice_limit (fun i=>zcast (b i)) C cp cv non (zcast a) m hm)
  apply H.congr'
  filter_upwards with n
  let B:=fun i=>gridHull (n+1) (C i)
  let S:=m • mixedHull (fun i=>zcast (b i)) B
  have hB(i:I):=gridHull_properties (n+1) (by omega) (C i) (cp i) (cv i) (non i)
  have f:∀a∈baseIndices b m,IsCompact {x:J→ℝ|(zcast a,x)∈S}:=by
    intro a _
    dsimp only [S]
    rw [mixed_dilation]
    exact mixed_fibre_compact _ _ (fun i=>(hB i).2.1.smul m) (fun i=>(hB i).2.2.1.smul m)
      (fun i=>(hB i).1.image _) (zcast a)
  have eq:=count_decompose (baseIndices b m) S (n+1) (by omega)
    (fun a z h=>in_base b m B (a,gridLift (n+1) z) h) f
  change _=(Nat.card {p:(R→ℤ)×(J→ℤ) //(zcast p.1,gridLift (n+1) p.2)∈S}:ℝ)*_
  rw [eq,Nat.cast_sum,Finset.sum_mul]

#print axioms semidiscrete_realization_count
end EhrhartCluster
