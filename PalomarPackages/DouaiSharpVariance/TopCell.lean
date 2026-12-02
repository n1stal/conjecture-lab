module
public import RidgeWeightedSum

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

noncomputable def finToRV (x:Fin (k+2)→ℝ): RV (Dim k) :=
  fun i=>x ((dimEquiv k).symm i)

theorem finToRV_reindex (x:RV (Dim k)) : finToRV (reindexR x)=x := by
  funext i
  simp [finToRV,reindexR]

theorem reindex_finToRV (x:Fin (k+2)→ℝ) : reindexR (finToRV x)=x := by
  funext i
  simp [finToRV,reindexR]

theorem finToRV_continuous : Continuous (finToRV (k:=k)) :=
  continuous_pi fun i=>continuous_apply ((dimEquiv k).symm i)

theorem reindex_mulVec (A:ZMat (Dim k)) (c:RV (Dim k)) :
    reindexR (castMat A *ᵥ c) =
      ((castMat A).submatrix (dimEquiv k) (dimEquiv k)) *ᵥ reindexR c := by
  ext i
  change (∑ j:Dim k,castMat A (dimEquiv k i) j*c j)=
    ∑ j:Fin (k+2),castMat A (dimEquiv k i) (dimEquiv k j)*c (dimEquiv k j)
  exact ((dimEquiv k).sum_comp (fun j=>castMat A (dimEquiv k i) j*c j)).symm

def bodyFin (P:ReflexiveHV (Dim k)) : Set (Fin (k+2)→ℝ) :=
  {x|finToRV x∈polyBody P}

def topCell (P:ReflexiveHV (Dim k)) (s:Finset (L k)) : Set (Fin (k+2)→ℝ) :=
  {x|finToRV x∈coneS s ∧ x∈bodyFin P}

theorem polyBody_closed (P:ReflexiveHV (Dim k)) : IsClosed (polyBody P) := by
  have he:polyBody P=⋂ u∈P.normals,{x:RV (Dim k)|scalar (castVec u) x≤1} := by ext x;simp [polyBody]
  rw [he]
  exact isClosed_iInter (fun u=>isClosed_iInter (fun _=>isClosed_le (scalar_continuous _) continuous_const))

theorem topCell_closed (P:ReflexiveHV (Dim k)) (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    {s:Finset (L k)} (hs:s∈F.maxCones) : IsClosed (topCell P s) :=
  ((fanCone_closed F hray hs).preimage finToRV_continuous).inter ((polyBody_closed P).preimage finToRV_continuous)

noncomputable def topHeights (P:ReflexiveHV (Dim k)) (A:ZMat (Dim k)) : Fin (k+2)→ℝ :=
  fun j=>P.heightZ (column A (dimEquiv k j))

theorem topHeights_pos (P:ReflexiveHV (Dim k)) (A:ZMat (Dim k)) (hn:A.det≠0) :
    ∀ j,0<topHeights P A j := by
  intro j
  change 0<(P.heightZ (column A (dimEquiv k j)):ℝ)
  exact_mod_cast P.heightZ_pos (column_nonzero A hn (dimEquiv k j))

theorem matrixCone_equiv (A:ZMat (Dim k)) (hn:A.det≠0) (x:RV (Dim k)) :
    x∈coneS (rays A)↔∃ c:RV (Dim k),(∀ j,0≤c j)∧castMat A *ᵥ c=x := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨fun j=>c (column A j),fun j=>hc.1 _ (col_mem_rays A j),?_⟩
    rw [←combo_matrix A hn]
    exact hc.2
  · rintro ⟨c,hc,he⟩
    let d:=measure A c
    refine ⟨d,fun r _=>measure_nonneg A c hc r,?_⟩
    rw [show rep (rays A) d=castMat A *ᵥ c from by
      ext i
      exact (rep_measure A hn c i).symm,he]

theorem topCell_eq_image (P:ReflexiveHV (Dim k)) (G:MatrixFan (Dim k))
    (hG:RefinesGeneral G P.radialFan) (_hu:∀ A∈G.cones,A.det.natAbs=1)
    {A:ZMat (Dim k)} (hA:A∈G.cones) :
    topCell P (rays A)=
      (((castMat A).submatrix (dimEquiv k) (dimEquiv k)).toLin') '' WeightedSimplex (topHeights P A) := by
  let B:Matrix (Fin (k+2)) (Fin (k+2)) ℝ:=(castMat A).submatrix (dimEquiv k) (dimEquiv k)
  let f:=B.toLin'
  obtain ⟨u,hu',hprofile⟩:=P.refined_cone_normal G hG hA
  have hprof:NormalProfile P (rays A) u := by
    refine ⟨hu',?_⟩
    intro r hr
    obtain ⟨j,_,rfl⟩:=mem_image.mp hr
    apply P.heightZ_eq_normal hu'
    rw [←basis_rep A j]
    exact hprofile _ (by intro i;split<;>norm_num)
  have hn:=G.nonsingular A hA
  have hscalar:∀ c:RV (Dim k),scalar (castVec u) (castMat A *ᵥ c)=
      ∑ j:Fin (k+2),topHeights P A j*(reindexR c) j := by
    intro c
    have hrep:castMat A *ᵥ c=rep (rays A) (measure A c) := by ext i;exact rep_measure A hn c i
    rw [hrep,scalar_rep]
    unfold rays
    rw [sum_image (fun _ _ _ _ he=>column_injective A hn he)]
    simp_rw [measure_column A hn,←cast_dotI]
    have hsum:∑ j:Dim k,c j*(dotI u (column A j):ℝ)=
      ∑ j:Dim k,(P.heightZ (column A j):ℝ)*c j := by
        apply sum_congr rfl
        intro j _
        rw [←hprof.2 _ (col_mem_rays A j),mul_comm]
    rw [hsum]
    exact ((dimEquiv k).sum_comp (fun j=>(P.heightZ (column A j):ℝ)*c j)).symm
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc,he⟩:=(matrixCone_equiv A hn (finToRV x)).mp hx.1
    have hmem:reindexR c∈WeightedSimplex (topHeights P A) := by
      refine ⟨fun j=>hc _,?_⟩
      rw [←hscalar c,he]
      exact hx.2 u hu'
    refine ⟨reindexR c,hmem,?_⟩
    change B *ᵥ reindexR c=x
    rw [←reindex_mulVec A c,he,reindex_finToRV]
  · rintro ⟨d,hd,rfl⟩
    let c:RV (Dim k):=finToRV d
    have hc:∀ j,0≤c j:=fun j=>hd.1 _
    have he:finToRV (f d)=castMat A *ᵥ c := by
      have hh:=reindex_mulVec A c
      rw [reindex_finToRV] at hh
      change reindexR (castMat A *ᵥ c)=f d at hh
      rw [←hh,finToRV_reindex]
    constructor
    · rw [he]
      exact (matrixCone_equiv A hn _).mpr ⟨c,hc,rfl⟩
    · intro v hv
      change scalar (castVec v) (finToRV (f d))≤1
      rw [he]
      have hcone:castMat A *ᵥ c∈coneS (rays A):=(matrixCone_equiv A hn _).mpr ⟨c,hc,rfl⟩
      apply le_trans (normalProfile_scalar_max P hprof hcone v hv)
      rw [hscalar c,reindex_finToRV]
      exact hd.2

#print axioms topCell_eq_image
end DouaiBarycentric


