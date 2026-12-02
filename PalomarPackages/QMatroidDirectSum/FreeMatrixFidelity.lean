module
public import FreeRankFidelity
public import Mathlib.LinearAlgebra.Pi
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u} [hF:Field F][hK:Field K]
variable {E1 E2:Type*}[hE1:Fintype E1][hDec1:DecidableEq E1][hE2:Fintype E2][hDec2:DecidableEq E2]
variable {r1 r2:ℕ}

def inputSplit : (E1⊕E2→F)≃ₗ[F] (E1→F)×(E2→F) :=
  LinearEquiv.sumArrowLequivProdArrow E1 E2 F F

def outputSplit : (Fin (r1+r2)→K)≃ₗ[K] (Fin r1→K)×(Fin r2→K) :=
  (LinearEquiv.funCongrLeft K K finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin r1) (Fin r2) K K)

/-- The literal upper-triangular block matrix, stored as its labelled columns
with rows flattened to Fin (r1+r2). -/
def combinedColumns (a:E1→Fin r1→K)(b:E2→Fin r2→K)(T:E2→Fin r1→K):
    E1⊕E2→Fin (r1+r2)→K := fun e j =>
  Sum.elim (fun i=>Sum.elim (fun x=>a x i) (fun y=>T y i) e)
    (fun i=>Sum.elim (fun _x=>0) (fun y=>b y i) e) (finSumFinEquiv.symm j)

theorem combinedImage_split (f:F→+*K)(a:E1→Fin r1→K)(b:E2→Fin r2→K)(T:E2→Fin r1→K)
    (u:E1⊕E2→F) :
    outputSplit (FulcherCoordinate.representedVector f (combinedColumns a b T) u)=
      blockImage f a b T (inputSplit u) := by
  apply Prod.ext
  · funext i
    change (FulcherCoordinate.representedVector f (combinedColumns a b T) u) (finSumFinEquiv (Sum.inl i))=
      matrixImage a (embedded f (fun x=>u (Sum.inl x))) i+
        matrixImage T (embedded f (fun x=>u (Sum.inr x))) i
    simp [FulcherCoordinate.representedVector,combinedColumns,matrixImage,embedded,
      Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Function.comp_apply]
  · funext i
    change (FulcherCoordinate.representedVector f (combinedColumns a b T) u) (finSumFinEquiv (Sum.inr i))=
      matrixImage b (embedded f (fun x=>u (Sum.inr x))) i
    simp [FulcherCoordinate.representedVector,combinedColumns,matrixImage,embedded,
      Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Function.comp_apply]

/-- The block model is exactly the usual finite-extension matrix representation
after the standard isomorphism between coordinate sums and products. -/
theorem blockRank_matrix_fidelity (f:F→+*K)(a:E1→Fin r1→K)(b:E2→Fin r2→K)(T:E2→Fin r1→K)
    (U:Submodule F ((E1→F)×(E2→F))) :
    blockRank f a b T U=
      representedRank f (combinedColumns a b T) (U.comap inputSplit.toLinearMap) := by
  unfold blockRank representedRank FulcherCoordinate.representedRank
  let A:=span K (FulcherCoordinate.representedVector f (combinedColumns a b T) ''
    ((U.comap inputSplit.toLinearMap):Set (E1⊕E2→F)))
  have he : A.map outputSplit.toLinearMap=span K (blockImage f a b T '' (U:Set _)) := by
    dsimp only [A]
    rw [Submodule.map_span,Set.image_image]
    apply congrArg (span K)
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨inputSplit u,hu,(combinedImage_split f a b T u).symm⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨inputSplit.symm u,?_,?_⟩
      · change inputSplit (inputSplit.symm u)∈U
        simpa using hu
      · change outputSplit (FulcherCoordinate.representedVector f (combinedColumns a b T) (inputSplit.symm u))=blockImage f a b T u
        rw [combinedImage_split,LinearEquiv.apply_symm_apply]
  rw [←he,LinearEquiv.finrank_map_eq]
#print axioms blockRank_matrix_fidelity
end
end QFreeProduct
