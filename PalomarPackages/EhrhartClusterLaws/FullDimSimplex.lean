module
public import ExtractFrame
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section
set_option linter.unnecessarySimpa false
open Set Matrix Module Finset MeasureTheory
namespace EhrhartCluster
variable {d:ℕ}
def vertexHull (S:Finset (ZVec d)):Set (Fin d→ℝ):=convexHull ℝ (castPoint '' (S:Set _))
def refVertices (d:ℕ):Set (Fin d→ℝ):=insert 0 (Set.range fun i:Fin d=>Pi.single i (1:ℝ))
def refSimplex (d:ℕ):Set (Fin d→ℝ):=convexHull ℝ (refVertices d)
theorem refSimplex_pos (d:ℕ):0<volume.real (refSimplex d):=by
  have E:affineSpan ℝ (refVertices d)=⊤:=by
    rw [refVertices,affineSpan_insert_zero]
    have H:Submodule.span ℝ (Set.range fun i:Fin d=>Pi.single i (1:ℝ))=⊤:=by
      rw [show (fun i:Fin d=>Pi.single i (1:ℝ))=⇑(Pi.basisFun ℝ (Fin d)) from funext (fun i=>(Pi.basisFun_apply _ _ i).symm)]
      exact (Pi.basisFun ℝ (Fin d)).span_eq
    rw [H];rfl
  have cp:IsCompact (refSimplex d):=((Set.finite_range _).insert 0).isCompact_convexHull ℝ
  exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume
     (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr E)).ne' cp.measure_ne_top
theorem positive_hull_has_columns (S:Finset (ZVec d))(h:0<volume.real (vertexHull S)):
    ∃t:Fin d→↥S,(columns (fun i=>(t i).val)).det≠0:=by
  classical
  let T:=castPoint '' (S:Set (ZVec d))
  have span:Submodule.span ℝ T=⊤:=by
    by_contra hn
    have H:=Measure.addHaar_submodule volume (Submodule.span ℝ T) hn
    have le:vertexHull S⊆(Submodule.span ℝ T:Set _):=convexHull_min Submodule.subset_span (Submodule.convex _)
    have z:=measure_mono_null le H
    exact h.ne' (by simp [Measure.real,z])
  obtain ⟨B,hB,sp,li⟩:=exists_linearIndependent ℝ T
  have BS:Submodule.span ℝ (Set.range ((↑):B→(Fin d→ℝ)))=⊤:=by
    simpa [sp,span]
  let bb:=Basis.mk li BS.ge
  let _:Finite B:=((S.finite_toSet.image castPoint).subset hB).to_subtype
  let _:Fintype B:=Fintype.ofFinite B
  have cd:Fintype.card B=d:=by simpa using (Module.finrank_eq_card_basis bb).symm
  let e:Fin d≃B:=Fintype.equivOfCardEq (by simpa using cd.symm)
  choose t ht he using fun i:Fin d=>hB (e i).property
  let u:Fin d→↥S:=fun i=>⟨t i,ht i⟩
  let A:=columns (fun i=>(u i).val)
  let A':=A.map (Int.cast:ℤ→ℝ)
  have col:A'.col=fun i=>(e i).val:=by
    funext i;exact he i
  have un:IsUnit A':=Matrix.linearIndependent_col_iff_isUnit.mp (by rw [col];exact li.comp e e.injective)
  refine ⟨u,?_⟩
  have detR:A'.det≠0:=((Matrix.isUnit_iff_isUnit_det A').mp un).ne_zero
  have e':A'.det=(A.det:ℝ):=((Int.castRingHom ℝ).map_det A).symm
  exact fun z=>detR (by rw [e',z];simp)
#print axioms positive_hull_has_columns
#print axioms refSimplex_pos
end EhrhartCluster
