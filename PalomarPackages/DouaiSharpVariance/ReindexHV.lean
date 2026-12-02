module
public import WeightedVarianceIdentity
public import SupportHV

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

noncomputable def finToLV (x:Fin (k+2)→ℤ):L k := fun i=>x ((dimEquiv k).symm i)

theorem finToLV_reindex (x:L k) : finToLV (reindexZ x)=x := by
  funext i
  simp [finToLV,reindexZ]

theorem reindex_finToLV (x:Fin (k+2)→ℤ) : reindexZ (finToLV x)=x := by
  funext i
  simp [finToLV,reindexZ]

theorem reindexZ_injective : Function.Injective (reindexZ (k:=k)) :=
  fun x y h=>by rw [←finToLV_reindex x,←finToLV_reindex y,h]

/-- Reindex the actual integral H/V polytope to the ambient Fin
coordinates used by the analytic support-volume framework. -/
noncomputable def reindexed (P:ReflexiveHV (Dim k)) : ReflexiveHV (Fin (k+2)) where
  vertices:=P.vertices.image reindexZ
  normals:=P.normals.image reindexZ
  normals_nonempty:=P.normals_nonempty.image _
  vertex_bound:=by
    intro u hu v hv
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hu
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hv
    change dotProduct (fun i=>(reindexZ a i:ℝ)) (reindexR (castVec b))≤1
    rw [reindex_scalar]
    exact P.vertex_bound a ha b hb
  hv:=by
    intro x hx
    have hbody:∀ u∈P.normals,scalar (castVec u) (finToRV x)≤1 := by
      intro u hu
      have h:=hx (reindexZ u) (mem_image.mpr ⟨u,hu,rfl⟩)
      change dotProduct (fun i=>(reindexZ u i:ℝ)) x≤1 at h
      rw [←reindex_finToRV x,reindex_scalar] at h
      exact h
    obtain ⟨c,hc,hsum⟩:=P.hv (finToRV x) hbody
    let d:(Fin (k+2)→ℤ)→ℝ:=fun v=>c (finToLV v)
    refine ⟨d,⟨?_,?_⟩,?_⟩
    · intro v hv
      obtain ⟨a,ha,rfl⟩:=mem_image.mp hv
      dsimp [d];rw [finToLV_reindex]
      exact hc.1 a ha
    · ext i
      change (∑ v∈P.vertices.image reindexZ,d v*(v i:ℝ))=x i
      rw [sum_image (fun _ _ _ _ he=>reindexZ_injective he)]
      have hsum':∑ v∈P.vertices,d (reindexZ v)*(reindexZ v i:ℝ)=
         ∑ v∈P.vertices,c v*(v (dimEquiv k i):ℝ) := by
        apply sum_congr rfl;intro v _
        dsimp [d]
        rw [finToLV_reindex]
        rfl
      rw [hsum']
      have hh:=congrFun hc.2 (dimEquiv k i)
      change (∑ v∈P.vertices,c v*(v (dimEquiv k i):ℝ))=finToRV x (dimEquiv k i) at hh
      rw [hh]
      simp [finToRV]
    · rw [sum_image (fun _ _ _ _ he=>reindexZ_injective he)]
      have he:∑ v∈P.vertices,d (reindexZ v)=∑ v∈P.vertices,c v:=by
        apply sum_congr rfl;intro v _
        dsimp [d];rw [finToLV_reindex]
      exact he.trans hsum

theorem reindexed_body (P:ReflexiveHV (Dim k)) :
    DouaiSharp.bodyOn (reindexed P).normals=bodyFin P := by
  ext x
  constructor
  · intro hx u hu
    have h:=hx (reindexZ u) (mem_image.mpr ⟨u,hu,rfl⟩)
    change dotProduct (fun i=>(reindexZ u i:ℝ)) x≤1 at h
    rw [←reindex_finToRV x,reindex_scalar] at h
    exact h
  · intro hx u hu
    change u∈P.normals.image reindexZ at hu
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hu
    change dotProduct (fun i=>(reindexZ v i:ℝ)) x≤1
    rw [←reindex_finToRV x,reindex_scalar]
    exact hx v hv

theorem reindexed_facetStrict (P:ReflexiveHV (Dim k))
    (hstrict:∀ v∈P.normals,FacetStrict P v) :
    ∀ u∈(reindexed P).normals,∃ x:Fin (k+2)→ℝ,
      dotProduct (castVec u) x=1 ∧ ∀ v∈(reindexed P).normals,v≠u→dotProduct (castVec v) x<1 := by
  intro u hu
  change u∈P.normals.image reindexZ at hu
  obtain ⟨a,ha,rfl⟩:=mem_image.mp hu
  obtain ⟨y,hy,hys⟩:=hstrict a ha
  refine ⟨reindexR y,?_,?_⟩
  · exact (reindex_scalar a y).trans hy
  · intro v hv hne
    change v∈P.normals.image reindexZ at hv
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hv
    have hn:b≠a:=fun h=>hne (congrArg reindexZ h)
    change dotProduct (fun i=>(reindexZ b i:ℝ)) (reindexR y)<1
    rw [reindex_scalar]
    exact hys b hb hn

#print axioms reindexed_body
#print axioms reindexed_facetStrict
end DouaiBarycentric


