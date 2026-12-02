module
public import MovingMixedHull
@[expose] public section
open Set Matrix Module Finset MeasureTheory Filter Topology Metric
open scoped Pointwise
namespace EhrhartCluster
variable {E F:Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
theorem smul_image_linear (L:E→ₗ[ℝ] F)(m:ℝ)(P:Set E):
    m • (L '' P)=L '' (m • P):=by
  ext x;constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨m • z,⟨z,hz,rfl⟩,map_smul L _ _⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨L z,⟨z,hz,rfl⟩,(map_smul L _ _).symm⟩
variable {ι I:Type*} [Fintype I] [Fintype ι] [DecidableEq ι] {M:Submodule ℤ (ι→ℤ)}{r:ℕ}
variable (s:Basis.SmithNormalForm M ι r)
noncomputable def rebuildMap (A:Matrix ι ι ℤ):((Fin r→ℝ)×(freeIndex s→ℝ))→ₗ[ℝ](ι→ℝ):=
  ((A.map Int.cast).toLin').comp (adaptEquiv s).symm.toLinearMap
theorem rebuilt_volume (A:Matrix ι ι ℤ)(hn:A.det≠0)(P:Set ((Fin r→ℝ)×(freeIndex s→ℝ))):
    volume.real (rebuildMap s A '' P)=(Nat.card (annihilator (rowLattice A)):ℝ)*
        volume.real P/(Nat.card (baseLayers s):ℝ):=by
  have E:rebuildMap s A '' P=transformedBody A ((adaptEquiv s).symm '' P):=by
    simp only [transformedBody,Set.image_image];rfl
  have V:=adapt_volume s ((adaptEquiv s).symm '' P)
  rw [Set.image_image,show (fun x=>(adaptEquiv s) ((adaptEquiv s).symm x))=id by funext x;exact (adaptEquiv s).apply_symm_apply _,Set.image_id] at V
  have dn:(Nat.card (baseLayers s):ℝ)≠0:=by simp [Nat.card_eq_fintype_card,Fintype.card_ne_zero]
  rw [E,physical_real_volume A hn,eq_div_iff dn]
  rw [V];ring
theorem rebuilt_count_layers (A:Matrix ι ι ℤ)(hn:A.det≠0)(H:annihilator (rowLattice A)≤annihilator M)
    (b:I→Fin r→ℤ)(C:I→Set (freeIndex s→ℝ))(cp:∀i,IsCompact (C i))
    (cv:∀i,Convex ℝ (C i))(non:∀i,(C i).Nonempty)(m:ℕ):
    Nat.card (latticePoints ((m:ℝ) • (rebuildMap s A '' mixedHull (fun i=>zcast (b i)) C)))=
    ∑a∈baseIndices b m,Nat.card (sectionPoints s (annihilator (rowLattice A)) a
      {x|(zcast a,x)∈(m:ℝ) • mixedHull (fun i=>zcast (b i)) C}):=by
  let K:=(m:ℝ) • mixedHull (fun i=>zcast (b i)) C
  rw [smul_image_linear]
  change Nat.card (latticePoints (rebuildMap s A '' K))=_
  have E:rebuildMap s A '' K=transformedBody A ((adaptEquiv s).symm '' K):=by
    simp only [transformedBody,Set.image_image];rfl
  rw [E]
  apply actual_count_layers s A hn H
  · exact fun a _=>dilated_fibre_compact _ _ cp cv non _ (zcast a)
  · intro a v
    constructor
    · rintro ⟨p,hp,e⟩
      have ep: p=(zcast a,v):=(adaptEquiv s).symm.injective e
      subst p
      exact ⟨in_base b m C (a,v) hp,hp⟩
    · intro h;exact ⟨_,h.2,rfl⟩
#print axioms rebuilt_count_layers
#print axioms rebuilt_volume
end EhrhartCluster
