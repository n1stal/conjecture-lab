module
public import RowProjection
@[expose] public section
namespace FulcherCoordinate
noncomputable section
open Set Module Submodule Matrix
set_option linter.unusedSectionVars false
variable {E J F K:Type*}[hE:Fintype E][hDecE:DecidableEq E][hJ:Fintype J][hDecJ:DecidableEq J][hF:Field F][hK:Field K]
variable {r:ℕ}

/-- Actual image of a base-field vector under the extension-field matrix. -/
def representedVector (f:F→+*K)(a:E→Fin r→K)(u:E→F):Fin r→K :=
  (Matrix.of fun j i=>a i j) *ᵥ (f ∘ u)

def representedRank (f:F→+*K)(a:E→Fin r→K)(U:Submodule F (E→F)):ℕ :=
  finrank K (span K (representedVector f a '' (U:Set (E→F))))

theorem representedRank_matrix (f:F→+*K)(a:E→Fin r→K)
    (U:Submodule F (E→F))(Y:Matrix E J F)(hU:LinearMap.range Y.mulVecLin=U):
    representedRank f a U=((Matrix.of fun j i=>a i j)*(Y.map f)).rank := by
  let A:Matrix (Fin r) E K:=Matrix.of fun j i=>a i j
  let B:Matrix (Fin r) J K:=A*(Y.map f)
  change finrank K (span K (representedVector f a '' (U:Set (E→F))))=B.rank
  rw [Matrix.rank_eq_finrank_span_cols]
  apply congrArg (fun X:Submodule K (Fin r→K)=>finrank K X)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    have hu':u∈LinearMap.range Y.mulVecLin:=hU.symm ▸ hu
    obtain ⟨c,hc⟩:=hu'
    change Y *ᵥ c=u at hc
    have hMap: f∘u=(Y.map f)*ᵥ(f∘c):=by
      rw [←hc]
      funext i
      exact RingHom.map_mulVec f Y c i
    change A *ᵥ (f∘u) ∈ span K (range B.col)
    rw [hMap,Matrix.mulVec_mulVec]
    change B.mulVecLin (f∘c)∈_
    rw [←Matrix.range_mulVecLin]
    exact LinearMap.mem_range_self _ _
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hy:Y.col j∈U:=by
      rw [←hU,Matrix.range_mulVecLin]
      exact subset_span ⟨j,rfl⟩
    apply subset_span
    refine ⟨Y.col j,hy,?_⟩
    ext i
    change (∑ e:E,a e i * f (Y e j))=B i j
    rfl

theorem representedRank_coord (f:F→+*K)(a:E→Fin r→K)(S:Set E):
    representedRank f a (Pi.spanSubset F S)=RecskiRank.vrank (K:=K) a S := by
  unfold representedRank
  change finrank K (span K (representedVector f a '' (Pi.spanSubset F S:Set (E→F))))=
    finrank K (span K (a '' S))
  apply congrArg (fun X:Submodule K (Fin r→K)=>finrank K X)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    have h:representedVector f a u=∑ e:E,f (u e) • a e:=by
      ext i
      simp [representedVector,mulVec,dotProduct,mul_comm]
    rw [h]
    apply Submodule.sum_mem
    intro e _
    by_cases he:e∈S
    · exact smul_mem _ _ (subset_span ⟨e,he,rfl⟩)
    · rw [Pi.mem_spanSubset_iff.mp hu e he,map_zero,zero_smul]
      exact zero_mem _
  · apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    apply subset_span
    refine ⟨Pi.single e 1,?_,?_⟩
    · apply Pi.mem_spanSubset_iff.mpr
      intro i hi
      have hne:i≠e:=fun h=>hi (h.symm ▸ he)
      simp [hne]
    · ext i
      simp [representedVector,mulVec,dotProduct,Function.comp_apply,Pi.single_apply,Finset.sum_ite_eq']

#print axioms representedRank_matrix
#print axioms representedRank_coord
end
end FulcherCoordinate
