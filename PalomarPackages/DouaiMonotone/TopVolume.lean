module
public import TopCell

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

theorem topCell_volume (P:ReflexiveHV (Dim k)) (G:MatrixFan (Dim k))
    (hG:RefinesGeneral G P.radialFan) (hu:∀ A∈G.cones,A.det.natAbs=1)
    {A:ZMat (Dim k)} (hA:A∈G.cones) :
    volume (topCell P (rays A))=
      ENNReal.ofReal ((∏ r∈rays A,(P.heightZ r:ℝ)⁻¹)/(k+2).factorial) := by
  let B:Matrix (Fin (k+2)) (Fin (k+2)) ℝ:=(castMat A).submatrix (dimEquiv k) (dimEquiv k)
  have hdet:|LinearMap.det B.toLin'|=1 := by
    rw [←LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']
    unfold B
    rw [Matrix.det_submatrix_equiv_self,cast_det_eq]
    have hunit:IsUnit A.det:=Int.isUnit_iff_natAbs_eq.mpr (hu A hA)
    rcases Int.isUnit_iff.mp hunit with h|h <;> rw [h] <;> norm_num
  rw [topCell_eq_image P G hG hu hA]
  change volume (B.toLin' '' WeightedSimplex (topHeights P A))=_
  rw [Measure.addHaar_image_linearMap,hdet,ENNReal.ofReal_one,one_mul,
    weightedSimplex_volume _ (topHeights_pos P A (G.nonsingular A hA))]
  congr 2
  unfold topHeights
  rw [(dimEquiv k).prod_comp (fun j=>(P.heightZ (column A j):ℝ)⁻¹)]
  unfold rays
  rw [prod_image (fun _ _ _ _ he=>column_injective A (G.nonsingular A hA) he)]


#print axioms topCell_volume
end DouaiBarycentric

