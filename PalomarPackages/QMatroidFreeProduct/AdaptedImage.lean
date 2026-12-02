module
public import ImageSpan
public import BlockMatrix
@[expose] public section
namespace QFreeProduct
noncomputable section
open Set Submodule Module Matrix
set_option linter.unusedSectionVars false
universe u
variable {F K:Type u}[Field F][Field K]
variable {E1 E2:Type*}[Fintype E1][DecidableEq E1][Fintype E2][DecidableEq E2]
variable (U:Submodule F ((E1→F)×(E2→F)))

abbrev LIx := Fin (finrank F (firstSlice U))
abbrev RIx := Fin (finrank F (secondProjection U))
def adaptedVector : LIx U ⊕ RIx U →(E1→F)×(E2→F) :=
  Sum.elim (fun j=>(leftBasis U j,0)) (liftBasis U)

theorem adaptedVector_span : span F (range (adaptedVector U))=U := by
  rw [adaptedVector,Set.Sum.elim_range]
  exact adapted_span U

variable {r1 r2:ℕ}(f:F→+*K)(a:E1→Fin r1→K)(b:E2→Fin r2→K)(T:E2→Fin r1→K)

def adaptedImages : LIx U ⊕ RIx U →(Fin r1→K)×(Fin r2→K) :=
  blockImage f a b T ∘ adaptedVector U

theorem adapted_image_span : span K (range (adaptedImages U f a b T))=
    span K (blockImage f a b T '' (U:Set _)) := by
  change span K (range ((blockSemilinear f a b T) ∘ adaptedVector U))=
    span K (⇑(blockSemilinear f a b T) '' (U:Set _))
  rw [Set.range_comp,←semilinear_span_image f (blockSemilinear f a b T),
    adaptedVector_span U]

def adaptedMatrix : Matrix (Fin r1⊕Fin r2) (LIx U⊕RIx U) K :=
  fun i j=>Sum.elim (adaptedImages U f a b T j).1 (adaptedImages U f a b T j).2 i

theorem adaptedMatrix_rank : (adaptedMatrix U f a b T).rank=blockRank f a b T U := by
  let e:= (LinearEquiv.sumArrowLequivProdArrow (Fin r1) (Fin r2) K K).symm
  have hcol:(adaptedMatrix U f a b T).col=e∘adaptedImages U f a b T:=by
    funext j i
    cases i <;> rfl
  rw [Matrix.rank_eq_finrank_span_cols,hcol,Set.range_comp]
  change finrank K (span K (e.toLinearMap '' range (adaptedImages U f a b T)))=_
  rw [←Submodule.map_span,LinearEquiv.finrank_map_eq,
    adapted_image_span U f a b T]
  rfl

theorem lc_single {I:Type*}[Fintype I][DecidableEq I] {W:Type*}[AddCommMonoid W][Module K W]
    (v:I→W)(i:I) : Fintype.linearCombination K v (Pi.single i 1)=v i:=by
  simp [Fintype.linearCombination_apply,Pi.single_apply,Finset.sum_ite_eq']

theorem matrixLinear_columns (L:(E2→K)→ₗ[K](Fin r1→K)):
    matrixLinear (fun j=>L (Pi.single j 1)) = L :=by
  apply (Pi.basisFun K E2).ext
  intro j
  rw [Pi.basisFun_apply]
  ext i
  change (∑ e:E2,L (Pi.single e 1) i * (Pi.single j (1:K):E2→K) e)=_
  simp [Pi.single_apply,Finset.sum_ite_eq']

theorem adaptedImages_left (j:LIx U) :
    adaptedImages U f a b T (Sum.inl j)=
      QFree.blockMap (leftLinear U f a) (offsetLinear U f a+(matrixLinear T).comp (coordLinear U f)) (rightLinear U f b)
      (Pi.single j 1,0) := by
  rw [QFree.blockMap_apply]
  simp only [map_zero,add_zero]
  rw [leftLinear,lc_single]
  change (factorSemilinear f a (leftBasis U j)+factorSemilinear f T 0,factorSemilinear f b 0)=_
  simp

theorem adaptedImages_right (j:RIx U) :
    adaptedImages U f a b T (Sum.inr j)=
      QFree.blockMap (leftLinear U f a) (offsetLinear U f a+(matrixLinear T).comp (coordLinear U f)) (rightLinear U f b)
      (0,Pi.single j 1) := by
  rw [QFree.blockMap_apply]
  simp only [map_zero,zero_add,LinearMap.add_apply,LinearMap.comp_apply,offsetLinear,rightLinear,coordLinear,lc_single]
  change (factorSemilinear f a (liftBasis U j).1+factorSemilinear f T (liftBasis U j).2,
    factorSemilinear f b (liftBasis U j).2)=_
  rw [liftBasis_snd U j]
  rfl

theorem blockRank_range :
    blockRank f a b T U = finrank K
      (QFree.blockMap (leftLinear U f a) (offsetLinear U f a+(matrixLinear T).comp (coordLinear U f)) (rightLinear U f b)).range := by
  rw [←adaptedMatrix_rank U f a b T,←QFree.productMatrix_rank]
  apply congrArg Matrix.rank
  ext i j
  rw [QFree.productMatrix,LinearMap.toMatrix_apply]
  rcases j with j|j
  · rw [QFree.productCoordBasis_inl,←adaptedImages_left U f a b T j]
    cases i
    · rw [QFree.productCoordBasis_repr_inl]
      rfl
    · rw [QFree.productCoordBasis_repr_inr]
      rfl
  · rw [QFree.productCoordBasis_inr,←adaptedImages_right U f a b T j]
    cases i
    · rw [QFree.productCoordBasis_repr_inl]
      rfl
    · rw [QFree.productCoordBasis_repr_inr]
      rfl

#print axioms adaptedMatrix_rank
#print axioms adaptedImages_right
end
end QFreeProduct
