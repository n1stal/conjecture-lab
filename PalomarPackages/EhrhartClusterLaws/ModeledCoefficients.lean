module
public import ExtractFrame
public import ConstructiveLaws
@[expose] public section
open Set Matrix Module Finset MeasureTheory Filter Topology Metric
open scoped Pointwise
namespace EhrhartCluster
variable {ι I:Type*} [Fintype I] [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable (s:Basis.SmithNormalForm M ι r)
noncomputable def standardHStar (P:Set (ι→ℝ))(j:ℕ):ℝ:=
  ehrhartDifference (Fintype.card ι) j (fun m=>(Nat.card (latticePoints ((m:ℝ) • P)):ℝ))/
     (((Fintype.card ι).factorial:ℝ)*volume.real P)
theorem frame_dimension : Fintype.card ι=r+Fintype.card (freeIndex s):=by
  simpa using (adaptEquiv s).finrank_eq
theorem modeled_hstar_limit (A:ℕ→Matrix ι ι ℤ) [Nonempty (freeIndex s)] [∀n,Fintype (grids A n)]
    (F:GridFrame s A)(b:I→Fin r→ℤ)(C:I→Set (freeIndex s→ℝ))(D:ℕ→I→Set (freeIndex s→ℝ))
    (L:LayersTrack C D)(vol:0<volume.real (mixedHull (fun i=>zcast (b i)) C))(j:ℕ):
    Tendsto (fun n=>standardHStar (rebuildMap s (A n) '' mixedHull (fun i=>zcast (b i)) (D n)) j)
      atTop (𝓝 (explicitMixedLaw b C j)):=by
  let d:=Fintype.card ι
  let p:=fun n=>rebuildMap s (A n) '' mixedHull (fun i=>zcast (b i)) (D n)
  let N:=fun n=>(Fintype.card (grids A n):ℝ)
  let B:ℝ:=Nat.card (baseLayers s)
  have nb:B≠0:=by simp [B,Nat.card_eq_fintype_card,Fintype.card_ne_zero]
  have nn(n:ℕ):N n≠0:=by simp [N,Fintype.card_ne_zero]
  have H:=ehrhartDifference_limit d j (fun n m=>(Nat.card (latticePoints ((m:ℝ) • p n)):ℝ)*(N n)⁻¹)
     (fun m=>mixedSum b C m*B⁻¹) (fun m=>by simpa only [div_eq_mul_inv] using modeled_counts s A F b C D L m)
  simp only [ehrhartDifference_mul] at H
  let _:Measure.IsAddHaarMeasure (volume:Measure ((Fin r→ℝ)×(freeIndex s→ℝ))):=by
    rw [Measure.volume_eq_prod];infer_instance
  have V:=L.hull_volume (fun i=>zcast (b i))
  have T:=H.div ((tendsto_const_nhds (x:=(d.factorial:ℝ))).mul (V.mul (tendsto_const_nhds (x:=B⁻¹))))
    (mul_ne_zero (by positivity) (mul_ne_zero vol.ne' (inv_ne_zero nb)))
  have ds:d=Fintype.card (Fin r)+Fintype.card (freeIndex s):=by simpa [d] using frame_dimension s
  rw [show explicitMixedLaw b C j=ehrhartDifference d j (fun m=>mixedSum b C m)/
     ((d.factorial:ℝ)*volume.real (mixedHull (fun i=>zcast (b i)) C)) by rw [ds];rfl]
  convert T.congr' ?_ using 1
  · field_simp [nb]
  filter_upwards with n
  simp only [Pi.div_apply]
  change _=ehrhartDifference d j (fun m=>(Nat.card (latticePoints ((m:ℝ) • p n)):ℝ)) / ((d.factorial:ℝ)*volume.real (p n))
  rw [show volume.real (p n)=N n*volume.real (mixedHull (fun i=>zcast (b i)) (D n))/B by
     have W:=rebuilt_volume s (A n) (F.nonsing n) (mixedHull (fun i=>zcast (b i)) (D n))
     change volume.real (p n)=(Nat.card (grids A n):ℝ)*_/B at W
     simpa only [Nat.card_eq_fintype_card,N] using W]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
  field_simp [nn n,nb]
#print axioms modeled_hstar_limit
end EhrhartCluster
