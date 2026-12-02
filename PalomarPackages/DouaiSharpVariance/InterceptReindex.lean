module
public import SylvesterLengths
public import ReindexHV

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
open InterceptData
variable {k:Nat}

/-- Reindex any concrete intercept data to the canonical geometric
ambient coordinates without changing its finite H/V description. -/
noncomputable def reindexIntercept (S:InterceptData (Fin (k+2))) : InterceptData (Dim k) where
  d:=fun i=>S.d ((dimEquiv k).symm i)
  M:=S.M
  positive:=fun i=>S.positive _
  Mpos:=S.Mpos
  divides:=fun i=>S.divides _
  sumUpper:=by
    have he:(∑ i:Dim k,S.M/S.d ((dimEquiv k).symm i))=∑ i:Fin (k+2),S.M/S.d i:=
      ((dimEquiv k).symm).sum_comp (fun i=>S.M/S.d i)
    rw [he]
    exact S.sumUpper

theorem reindexIntercept_upper (S:InterceptData (Fin (k+2))) :
    reindexZ (reindexIntercept S).upper=S.upper := by
  funext i
  simp [reindexZ,InterceptData.upper,reindexIntercept]

theorem reindexIntercept_lower (i:Dim k) :
    reindexZ (lower i)=lower ((dimEquiv k).symm i) := by
  funext j
  unfold reindexZ lower
  have he:dimEquiv k j=i↔j=(dimEquiv k).symm i := ((dimEquiv k).eq_symm_apply).symm
  simp [he]

theorem reindexIntercept_base :
    reindexZ (base (D:=Dim k))=base (D:=Fin (k+2)) := rfl

theorem reindexIntercept_vertex (S:InterceptData (Fin (k+2))) (i:Dim k) :
    reindexZ ((reindexIntercept S).vertex i)=S.vertex ((dimEquiv k).symm i) := by
  funext j
  unfold reindexZ InterceptData.vertex reindexIntercept
  have he:dimEquiv k j=i↔j=(dimEquiv k).symm i := ((dimEquiv k).eq_symm_apply).symm
  simp [he]

theorem reindexed_intercept_normals (S:InterceptData (Fin (k+2))) :
    (reindexed (reindexIntercept S).poly).normals=S.normals := by
  change ((reindexIntercept S).normals.image reindexZ)=_
  ext u
  constructor
  · rintro hu
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hu
    rcases mem_insert.mp hv with rfl|hv
    · rw [reindexIntercept_upper]
      exact S.upper_mem
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hv
      rw [reindexIntercept_lower]
      exact S.lower_mem _
  · intro hu
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_image.mpr ⟨(reindexIntercept S).upper,(reindexIntercept S).upper_mem,reindexIntercept_upper S⟩
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      let j:=dimEquiv k i
      refine mem_image.mpr ⟨lower j,(reindexIntercept S).lower_mem j,?_⟩
      rw [reindexIntercept_lower]
      simp [j]

theorem reindexed_intercept_vertices (S:InterceptData (Fin (k+2))) :
    (reindexed (reindexIntercept S).poly).vertices=S.vertices := by
  change ((reindexIntercept S).vertices.image reindexZ)=_
  ext u
  constructor
  · rintro hu
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hu
    rcases mem_insert.mp hv with rfl|hv
    · rw [reindexIntercept_base]
      exact mem_insert_self _ _
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hv
      rw [reindexIntercept_vertex]
      exact mem_insert_of_mem (mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
  · intro hu
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_image.mpr ⟨base,mem_insert_self _ _,reindexIntercept_base⟩
    · obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      let j:=dimEquiv k i
      refine mem_image.mpr ⟨(reindexIntercept S).vertex j,
        mem_insert_of_mem (mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩),?_⟩
      rw [reindexIntercept_vertex]
      simp [j]

noncomputable def sylvesterPoly (k:ℕ) : ReflexiveHV (Dim k) :=
  (reindexIntercept (sylvesterData k)).poly

theorem sylvesterPoly_strict (k:ℕ) :
    ∀ u∈(sylvesterPoly k).normals,FacetStrict (sylvesterPoly k) u :=
  (reindexIntercept (sylvesterData k)).strict_normals

theorem sylvesterPoly_reindexed_normals (k:ℕ) :
    (reindexed (sylvesterPoly k)).normals=(sylvesterData k).normals :=
  reindexed_intercept_normals _

#print axioms sylvesterPoly_reindexed_normals
end DouaiBarycentric

