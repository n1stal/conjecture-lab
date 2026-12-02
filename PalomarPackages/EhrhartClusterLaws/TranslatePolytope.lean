module
public import NecessaryLaw
@[expose] public section
set_option linter.unusedSimpArgs false
open Set Matrix Module Finset MeasureTheory Filter Topology
open scoped Pointwise
namespace EhrhartCluster
variable {d:ℕ}
theorem dilate_translate (m:ℕ)(v:ZVec d)(P:Set (Fin d→ℝ)):
    (m:ℝ) • (castPoint v +ᵥ P)=(castPoint (m • v) +ᵥ ((m:ℝ) • P)):=by
  have E:castPoint (m • v)=(m:ℝ) • castPoint v:=by funext i;simp [castPoint,nsmul_eq_mul]
  rw [E,←Set.image_smul,←Set.image_vadd,←Set.image_smul,←Set.image_vadd,Set.image_image,Set.image_image]
  congr 1;funext x;exact smul_add _ _ _
theorem translate_volume (v:ZVec d)(P:Set (Fin d→ℝ)):
    volume.real (castPoint v +ᵥ P)=volume.real P:=by
  unfold Measure.real
  rw [measure_vadd]
theorem translate_count (v:ZVec d)(P:Set (Fin d→ℝ))(m:ℕ):
    Nat.card (latticePoints ((m:ℝ) • (castPoint v +ᵥ P)))=Nat.card (latticePoints ((m:ℝ) • P)):=by
  rw [dilate_translate]
  let w:=m • v
  let C:=(m:ℝ) • P
  have cs(z:ZVec d):castPoint (z-w)=castPoint z-castPoint w:=by funext i;simp [castPoint]
  have ca(z:ZVec d):castPoint (w+z)=castPoint w+castPoint z:=by funext i;simp [castPoint]
  apply Nat.card_congr
  exact {
    toFun:=fun z=>⟨z.val-w,by
      obtain ⟨x,hx,he⟩:=z.property
      change castPoint w+x=castPoint z.val at he
      change castPoint (z.val-w)∈C
      rwa [cs,←he,add_sub_cancel_left]⟩
    invFun:=fun z=>⟨w+z.val,⟨castPoint z.val,z.property,(ca z.val).symm⟩⟩
    left_inv:=fun z=>Subtype.ext (show w+(z.val-w)=z.val by abel)
    right_inv:=fun z=>Subtype.ext (show (w+z.val)-w=z.val by abel) }
theorem translate_hstar (v:ZVec d)(P:Set (Fin d→ℝ))(j:ℕ):
    standardHStar (castPoint v +ᵥ P) j=standardHStar P j:=by
  simp only [standardHStar,translate_volume,translate_count]
theorem rebase_vertices (S:Finset (ZVec d))(h:0<volume.real (vertexHull S)):
    ∃T:Finset (ZVec d),0∈T ∧ volume.real (vertexHull T)=volume.real (vertexHull S) ∧
      ∀j,standardHStar (vertexHull T) j=standardHStar (vertexHull S) j:=by
  classical
  have hn:S.Nonempty:=by
    by_contra! h0
    simp [h0,vertexHull] at h
  obtain ⟨w,hw⟩:=hn
  let T:=S.image (fun z=>-w+z)
  have th:vertexHull T=castPoint (-w) +ᵥ vertexHull S:=by
    rw [vertexHull,show (T:Set (ZVec d))=(fun z=>-w+z) '' S from Finset.coe_image,
      Set.image_image,vertexHull,←convexHull_vadd]
    congr 1
    rw [←Set.image_vadd,Set.image_image]
    congr 1;funext z;funext i;simp [castPoint]
  refine ⟨T,Finset.mem_image.mpr ⟨w,hw,neg_add_cancel w⟩,?_,?_⟩
  · rw [th,translate_volume]
  · intro j;rw [th,translate_hstar]
theorem lattice_polytope_subsequence_law {d:ℕ}(S:ℕ→Finset (ZVec d))
    (pos:∀n,0<volume.real (vertexHull (S n)))(grow:Tendsto (fun n=>volume.real (vertexHull (S n))) atTop atTop):
  ∃σ:ℕ→ℕ, StrictMono σ∧∃m:MixedModel d,∀j,Tendsto (fun n=>standardHStar (vertexHull (S (σ n))) j) atTop (𝓝 (m.law j)):=by
  choose T hz hv hs using fun n=>rebase_vertices (S n) (pos n)
  obtain ⟨σ,hm,m,h⟩:=normalized_subsequence_law T hz (fun n=>by rw [hv];exact pos n) (by simpa only [hv] using grow)
  exact ⟨σ,hm,m,fun j=>by simpa only [hs] using h j⟩
#print axioms lattice_polytope_subsequence_law
end EhrhartCluster
