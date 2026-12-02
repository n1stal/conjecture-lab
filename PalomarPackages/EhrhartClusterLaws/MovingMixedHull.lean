module
public import ActualLayerCount
@[expose] public section
open Set Matrix Module Finset MeasureTheory Filter Topology Metric
open scoped Pointwise
namespace EhrhartCluster
variable {I F E:Type*} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem dilate_tracked {m t:ℝ}(hm:0≤m)(A B:Set E)(near:∀x∈A,∃y∈B,dist x y≤t):
    ∀x∈m • A,∃y∈m • B,dist x y≤m*t:=by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hd⟩:=near x hx
  refine ⟨m • y,⟨y,hy,rfl⟩,?_⟩
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hd) hm
theorem moving_slices_tracking (b:I→F)(C:I→Set E)(D:ℕ→I→Set E)
    (cv:∀i,Convex ℝ (C i))(non:∀i,(C i).Nonempty)
    (dv:∀n i,Convex ℝ (D n i))(nd:∀n i,(D n i).Nonempty)
    (tr:∀u:ℝ,0<u→∀ᶠ n in atTop,∀i,(∀x∈D n i,∃y∈C i,dist x y≤u)∧
      (∀y∈C i,∃x∈D n i,dist y x≤u))(m:ℝ)(hm:0≤m)(a:F):
    let S:=fun n=>{x:E|(a,x)∈m • mixedHull b (D n)}
    let K:={x:E|(a,x)∈m • mixedHull b C}
    ∀u:ℝ,0<u→∀ᶠ n in atTop,(∀x∈S n,∃y∈K,dist x y≤u)∧
      (∀y∈K,∃x∈S n,dist y x≤u):=by
  dsimp only
  intro u hu
  let t:=u/(m+1)
  have ht:0<t:=div_pos hu (by linarith)
  have sm:m*t≤u:=by dsimp [t];rw [←mul_div_assoc,div_le_iff₀ (by linarith)];nlinarith
  filter_upwards [tr t ht] with n hn
  let W:={w:I→ℝ|w∈simplexWeights I ∧ (∑i,w i • (m • b i))=a}
  have T(A B:I→Set E)(ac:∀i,Convex ℝ (A i))(bc:∀i,Convex ℝ (B i))
      (an:∀i,(A i).Nonempty)(bn:∀i,(B i).Nonempty)(h:∀i,∀x∈A i,∃y∈B i,dist x y≤t):
      ∀x∈{x|(a,x)∈m • mixedHull b A},∃y∈{y|(a,y)∈m • mixedHull b B},dist x y≤u:=by
    simp only [mixed_dilation]
    rw [mixedHull_fibre (fun i=>m • b i) (fun i=>m • A i) (fun i=>(ac i).smul m)
      (fun i=>(an i).image _) a,mixedHull_fibre (fun i=>m • b i) (fun i=>m • B i)
      (fun i=>(bc i).smul m) (fun i=>(bn i).image _) a]
    intro x hx
    obtain ⟨y,hy,hd⟩:=fixed_weights_tracking W (fun i=>m • A i) (fun i=>m • B i) 1 (m*t)
      (fun w hw=>hw.1) (fun i=>dilate_tracked hm _ _ (h i)) x hx
    exact ⟨y,hy,(by simpa using hd : dist x y≤m*t).trans sm⟩
  exact ⟨T _ _ (dv n) cv (nd n) non (fun i=>(hn i).1),T _ _ cv (dv n) non (nd n) (fun i=>(hn i).2)⟩
theorem dilated_fibre_compact (b:I→F)(C:I→Set E)(cp:∀i,IsCompact (C i))
    (cv:∀i,Convex ℝ (C i))(non:∀i,(C i).Nonempty)(m:ℝ)(a:F):
    IsCompact {x:E|(a,x)∈m • mixedHull b C}:=by
  rw [mixed_dilation]
  exact mixed_fibre_compact _ _ (fun i=>(cp i).smul _) (fun i=>(cv i).smul _) (fun i=>(non i).image _) a
omit [Fintype I] in
theorem dilated_fibre_convex (b:I→F)(C:I→Set E)(m:ℝ)(a:F):
    Convex ℝ {x:E|(a,x)∈m • mixedHull b C}:=by rw [mixed_dilation];exact mixed_fibre_convex _ _ a
#print axioms moving_slices_tracking
end EhrhartCluster
