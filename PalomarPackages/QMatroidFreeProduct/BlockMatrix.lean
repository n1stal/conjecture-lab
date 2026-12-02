module
public import BlockRankMaximum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Pi
@[expose] public section
noncomputable section
open Module Matrix LinearMap
namespace QFree
set_option linter.unusedSectionVars false
variable {K I J I' J' : Type*} [Field K]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype I'] [DecidableEq I'] [Fintype J'] [DecidableEq J']

def productCoordBasis (K I J : Type*) [Field K] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] : Basis (I⊕J) K ((I→K)×(J→K)) :=
  (Pi.basisFun K (I⊕J)).map (LinearEquiv.sumArrowLequivProdArrow I J K K)

def productMatrix
    (L : ((I→K)×(J→K)) →ₗ[K] ((I'→K)×(J'→K))) :
    Matrix (I'⊕J') (I⊕J) K :=
  LinearMap.toMatrix (productCoordBasis K I J) (productCoordBasis K I' J') L

theorem productMatrix_rank (L : ((I→K)×(J→K)) →ₗ[K] ((I'→K)×(J'→K))) :
    (productMatrix L).rank = finrank K L.range := by
  unfold productMatrix
  rw [Matrix.rank_eq_finrank_range_toLin _ (productCoordBasis K I' J') (productCoordBasis K I J),
    Matrix.toLin_toMatrix]

theorem productCoordBasis_inl (i : I) :
    productCoordBasis K I J (Sum.inl i) = (Pi.single i 1, (0:J→K)) := by
  ext k <;> simp [productCoordBasis, Pi.basisFun_apply, Pi.single_apply]

theorem productCoordBasis_inr (j : J) :
    productCoordBasis K I J (Sum.inr j) = ((0:I→K), Pi.single j 1) := by
  ext k <;> simp [productCoordBasis, Pi.basisFun_apply, Pi.single_apply]

theorem productCoordBasis_repr_inl (x : (I→K)×(J→K)) (i:I) :
    (productCoordBasis K I J).repr x (Sum.inl i) = x.1 i := by
  rcases x with ⟨x,y⟩
  simp [productCoordBasis]

theorem productCoordBasis_repr_inr (x : (I→K)×(J→K)) (j:J) :
    (productCoordBasis K I J).repr x (Sum.inr j) = x.2 j := by
  rcases x with ⟨x,y⟩
  simp [productCoordBasis]

theorem productMatrix_inl_inl (A : (I→K)→ₗ[K](I'→K))
    (B : (J→K)→ₗ[K](I'→K)) (C : (J→K)→ₗ[K](J'→K)) (i:I') (j:I) :
    productMatrix (blockMap A B C) (Sum.inl i) (Sum.inl j) = A (Pi.single j 1) i := by
  rw [productMatrix, LinearMap.toMatrix_apply, productCoordBasis_inl,
    productCoordBasis_repr_inl, blockMap_apply]
  simp

theorem productMatrix_inl_inr (A : (I→K)→ₗ[K](I'→K))
    (B : (J→K)→ₗ[K](I'→K)) (C : (J→K)→ₗ[K](J'→K)) (i:I') (j:J) :
    productMatrix (blockMap A B C) (Sum.inl i) (Sum.inr j) = B (Pi.single j 1) i := by
  rw [productMatrix, LinearMap.toMatrix_apply, productCoordBasis_inr,
    productCoordBasis_repr_inl, blockMap_apply]
  simp

theorem productMatrix_inr_inl (A : (I→K)→ₗ[K](I'→K))
    (B : (J→K)→ₗ[K](I'→K)) (C : (J→K)→ₗ[K](J'→K)) (i:J') (j:I) :
    productMatrix (blockMap A B C) (Sum.inr i) (Sum.inl j) = 0 := by
  rw [productMatrix, LinearMap.toMatrix_apply, productCoordBasis_inl,
    productCoordBasis_repr_inr, blockMap_apply]
  simp

theorem productMatrix_inr_inr (A : (I→K)→ₗ[K](I'→K))
    (B : (J→K)→ₗ[K](I'→K)) (C : (J→K)→ₗ[K](J'→K)) (i:J') (j:J) :
    productMatrix (blockMap A B C) (Sum.inr i) (Sum.inr j) = C (Pi.single j 1) i := by
  rw [productMatrix, LinearMap.toMatrix_apply, productCoordBasis_inr,
    productCoordBasis_repr_inr, blockMap_apply]

#print axioms productMatrix_rank
end QFree
