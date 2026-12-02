module
public import MixedHullVolume
public import SemidiscreteCount
@[expose] public section
open Set Filter MeasureTheory Metric Topology Finset
open scoped Pointwise
namespace EhrhartCluster
variable {I R J:Type*} [Fintype I] [Fintype R] [Fintype J]
set_option maxHeartbeats 1300000 in
theorem rounded_volume_limit (b:I→R→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))
    (cv:∀i,Convex ℝ (C i))(non:∀i,(C i).Nonempty):
    Tendsto (fun n:ℕ=>volume.real (mixedHull (fun i=>zcast (b i)) (fun i=>gridHull (n+1) (C i))))
      atTop (𝓝 (volume.real (mixedHull (fun i=>zcast (b i)) C))) :=by
  let _:Measure.IsAddHaarMeasure (volume:Measure ((R→ℝ)×(J→ℝ))):=by
    rw [Measure.volume_eq_prod];infer_instance
  have H(n:ℕ)(i:I):=gridHull_properties (n+1) (by omega) (C i) (cp i) (cv i) (non i)
  apply moving_body_volume (mixedHull (fun i=>zcast (b i)) C) (fun n:ℕ=>mixedHull (fun i=>zcast (b i)) (fun i=>gridHull (n+1) (C i))) (mixed_compact _ _ cp cv non) (convex_convexHull ℝ _)
    (fun _=>convex_convexHull ℝ _) (fun n=>mixed_compact _ _ (fun i=>(H n i).2.1)
       (fun i=>(H n i).2.2.1) (fun i=>(H n i).1))
  intro t ht
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const ht] with n hn
  have sl:1/((n+1:ℕ):ℝ)≤t:=by simpa only [Nat.cast_add,Nat.cast_one] using hn.le
  exact ⟨mixed_track_full _ _ _ (fun i=>(H n i).2.2.1) cv (fun i=>(H n i).1) non t ht.le
    (fun i x hx=>by obtain ⟨y,hy,hd⟩:=(H n i).2.2.2.2 x hx; exact ⟨y,hy,hd.trans sl⟩),
    mixed_track_full _ _ _ cv (fun i=>(H n i).2.2.1) non (fun i=>(H n i).1) t ht.le
    (fun i x hx=>by obtain ⟨y,hy,hd⟩:=(H n i).2.2.2.1 x hx; exact ⟨y,hy,hd.trans sl⟩)⟩
/-- The coefficient of x^j in (1−x)^(d+1) Σ L(m)x^m:
this definition is literal coefficient extraction, not a choice of convention. -/
noncomputable def ehrhartDifference (d j:ℕ)(L:ℕ→ℝ):ℝ:=
  ∑m∈range (j+1),(-1:ℝ)^(j-m)*(Nat.choose (d+1) (j-m):ℝ)*L m
theorem ehrhartDifference_limit (d j:ℕ)(T:ℕ→ℕ→ℝ)(L:ℕ→ℝ)
    (h:∀m,Tendsto (fun n=>T n m) atTop (𝓝 (L m))):
    Tendsto (fun n=>ehrhartDifference d j (T n)) atTop (𝓝 (ehrhartDifference d j L)):=
  tendsto_finsetSum _ (fun m _=>tendsto_const_nhds.mul (h m))
theorem ehrhartDifference_mul (d j:ℕ)(L:ℕ→ℝ)(c:ℝ):
    ehrhartDifference d j (fun m=>L m*c)=ehrhartDifference d j L*c:=by
  simp only [ehrhartDifference,Finset.sum_mul,mul_assoc]
/-- For every finite family of compact convex layers with full-dimensional
hull, ALL coefficients of the h*-numerator converge to an explicit law. -/
theorem semidiscrete_realization_ratio (b:I→R→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))
    (cv:∀i,Convex ℝ (C i))(non:∀i,(C i).Nonempty)
    (vol:0<volume.real (mixedHull (fun i=>zcast (b i)) C))(j:ℕ):
    let d:=Fintype.card R+Fintype.card J
    Tendsto (fun n:ℕ=> (ehrhartDifference d j (fun m=>(roundedCount b C (n+1) m:ℝ))*
       (1/((n:ℝ)+1))^Fintype.card J)/
       ((d.factorial:ℝ)*volume.real (mixedHull (fun i=>zcast (b i)) (fun i=>gridHull (n+1) (C i)))))
    atTop (𝓝 ((ehrhartDifference d j (fun m=>mixedSum b C m))/
       ((d.factorial:ℝ)*volume.real (mixedHull (fun i=>zcast (b i)) C)))):=by
  dsimp only
  let d:=Fintype.card R+Fintype.card J
  have H:=ehrhartDifference_limit d j (fun n m=>(roundedCount b C (n+1) m:ℝ)*(1/((n:ℝ)+1))^Fintype.card J)
    (fun m=>mixedSum b C m) (fun m=>semidiscrete_realization_count b C cp cv non m (Nat.cast_nonneg _))
  simp only [ehrhartDifference_mul] at H
  exact H.div (tendsto_const_nhds.mul (rounded_volume_limit b C cp cv non)) (mul_ne_zero (by positivity) vol.ne')
#print axioms semidiscrete_realization_ratio
end EhrhartCluster
