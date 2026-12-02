module
public import MovingGridCount
public import MixedFibreBasic
@[expose] public section
open Set Filter MeasureTheory Metric Topology Finset
open scoped Pointwise
namespace EhrhartCluster
variable {I F J:Type*} [Fintype I] [Fintype J] [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem scaled_tracking (m t:ℝ)(hm:0≤m)(A B:Set (J→ℝ))
    (near:∀x∈A,∃y∈B,dist x y≤t):∀x∈m • A,∃y∈m • B,dist x y≤m*t:=by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hd⟩:=near x hx
  refine ⟨m • y,⟨y,hy,rfl⟩,?_⟩
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hd) hm
/-- Exact limiting transverse layer count for the constructively rounded
finite-layer bodies and every dilation. -/
theorem rounded_slice_limit (b:I→F)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))
    (cv:∀i,Convex ℝ (C i))(non:∀i,(C i).Nonempty)(y:F)(m:ℝ)(hm:0≤m):
    Tendsto (fun n:ℕ=>(Nat.card {z:J→ℤ // (y,gridLift (n+1) z)∈
      m • mixedHull b (fun i=>gridHull (n+1) (C i))}:ℝ)*(1/((n:ℝ)+1))^Fintype.card J)
      atTop (𝓝 (volume.real {x:J→ℝ|(y,x)∈m • mixedHull b C})):=by
  simp only [mixed_dilation]
  let Z:=fun (n:ℕ) i=>gridHull (n+1) (C i)
  have H(n:ℕ)(i:I):=(gridHull_properties (n+1) (by omega) (C i) (cp i) (cv i) (non i))
  have N(n:ℕ)(i:I):((m • Z n i):Set (J→ℝ)).Nonempty:=(H n i).1.image _
  have N0(i:I):((m • C i):Set (J→ℝ)).Nonempty:=(non i).image _
  apply moving_grid_count _ (fun n=>{x:J→ℝ|(y,x)∈mixedHull (fun i=>m • b i) (fun i=>m • Z n i)})
  · exact mixed_fibre_compact _ _ (fun i=>(cp i).smul _) (fun i=>(cv i).smul _) N0 y
  · exact mixed_fibre_convex _ _ y
  · exact fun n=>mixed_fibre_convex _ _ y
  · exact fun n=>mixed_fibre_compact _ _ (fun i=>(H n i).2.1.smul _) (fun i=>(H n i).2.2.1.smul _) (N n) y
  · intro t ht
    have hu:Tendsto (fun n:ℕ=>m*(1/((n:ℝ)+1))) atTop (𝓝 0):=by
      simpa using (tendsto_const_nhds (x:=m)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hu.eventually_lt_const ht] with n hn
    let S1:={x:J→ℝ|(y,x)∈mixedHull (fun i=>m • b i) (fun i=>m • Z n i)}
    let S0:={x:J→ℝ|(y,x)∈mixedHull (fun i=>m • b i) (fun i=>m • C i)}
    change (∀x∈S1,∃v∈S0,dist x v≤t)∧(∀v∈S0,∃x∈S1,dist v x≤t)
    dsimp only [S1,S0]
    rw [mixedHull_fibre (fun i=>m • b i) (fun i=>m • Z n i) (fun i=>(H n i).2.2.1.smul _) (N n) y,mixedHull_fibre (fun i=>m • b i) (fun i=>m • C i) (fun i=>(cv i).smul _) N0 y]
    let W:={w:I→ℝ|w∈simplexWeights I ∧ (∑i,w i • (m • b i))=y}
    have ew(w:I→ℝ)(hw:w∈W): (∀i,0≤w i)∧∑i,w i=1:=hw.1
    have T(A B:I→Set (J→ℝ))(R:∀i,∀x∈A i,∃v∈B i,dist x v≤1/((n+1:ℕ):ℝ)):
        ∀x∈weightedSection W (fun i=>m • A i),∃v∈weightedSection W (fun i=>m • B i),dist x v≤t:=by
      have L:=fixed_weights_tracking W (fun i=>m • A i) (fun i=>m • B i) 1 _ ew
          (fun i=>scaled_tracking m _ hm _ _ (R i))
      intro x hx;obtain ⟨v,hv,hd⟩:=L x hx
      exact ⟨v,hv,(by simpa only [one_mul,Nat.cast_add,Nat.cast_one] using hd : dist x v≤m*(1/((n:ℝ)+1))).trans hn.le⟩
    exact ⟨T _ _ (fun i=>(H n i).2.2.2.2),T _ _ (fun i=>(H n i).2.2.2.1)⟩
#print axioms rounded_slice_limit
end EhrhartCluster
