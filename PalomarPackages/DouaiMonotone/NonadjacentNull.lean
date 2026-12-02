module
public import ReindexHV
public import SupportSymmetry

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

def RidgeStrictFin (A:Finset (Fin (k+2)→ℤ)) (u z:Fin (k+2)→ℤ) : Prop :=
  ∃ x:Fin (k+2)→ℝ,dotProduct (castVec u) x=1∧dotProduct (castVec z) x=1∧
    ∀ v∈A,v≠u→v≠z→dotProduct (castVec v) x<1

theorem ridgeStrict_reindex (P:ReflexiveHV (Dim k)) (u z:L k) :
    RidgeStrict P u z↔RidgeStrictFin (reindexed P).normals (reindexZ u) (reindexZ z) := by
  constructor
  · rintro ⟨x,hx,hz,hothers⟩
    refine ⟨reindexR x,(reindex_scalar u x).trans hx,(reindex_scalar z x).trans hz,?_⟩
    intro v hv hvu hvz
    change v∈P.normals.image reindexZ at hv
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hv
    have hu':w≠u:=fun h=>hvu (congrArg reindexZ h)
    have hz':w≠z:=fun h=>hvz (congrArg reindexZ h)
    change dotProduct (fun i=>(reindexZ w i:ℝ)) (reindexR x)<1
    rw [reindex_scalar]
    exact hothers w hw hu' hz'
  · rintro ⟨x,hx,hz,hothers⟩
    refine ⟨finToRV x,?_,?_,?_⟩
    · rw [←reindex_scalar u,reindex_finToRV]
      exact hx
    · rw [←reindex_scalar z,reindex_finToRV]
      exact hz
    · intro v hv hvu hvz
      have h:=hothers (reindexZ v) (mem_image.mpr ⟨v,hv,rfl⟩)
        (fun he=>hvu (reindexZ_injective he)) (fun he=>hvz (reindexZ_injective he))
      rw [←reindex_scalar v,reindex_finToRV]
      exact h

/-- If a true two-height section has no strict two-facet point, then
it lies in finitely many proper affine hyperplanes and its
actual Lebesgue volume is zero. -/
theorem nonadjacent_section_null_fin (A:Finset (Fin (k+2)→ℤ))
    (u z:Fin (k+2)→ℤ) (hu:u∈A) (hz:z∈A) (hne:u≠z)
    (hstrict:∀ v∈A,∃ x:Fin (k+2)→ℝ,dotProduct (castVec v) x=1∧
      ∀ w∈A,w≠v→dotProduct (castVec w) x<1)
    (g:(Fin (k+2)→ℝ)≃ₗ[ℝ] DouaiSharp.RC k)
    (gu:∀ x,(g x).1=dotProduct (castVec u) x)
    (gz:∀ x,(g x).2.1=dotProduct (castVec z) x)
    (hr:¬RidgeStrictFin A u z) :
    volume (ridgeSection g A)=0 := by
  let T:=A.filter (fun v=>v≠u∧v≠z)
  let W:Fin (k+2)→ℤ→Set (Fin k→ℝ) := fun _ _=>∅
  let Z:(Fin (k+2)→ℤ)→Set (Fin k→ℝ) :=
    fun v=>{y|dotProduct (castVec v) (g.symm (1,1,y))=1}
  have hsub:ridgeSection g A⊆⋃ v∈T,Z v := by
    intro y hy
    let x:=g.symm (1,1,y)
    have h1:dotProduct (castVec u) x=1 := by rw [←gu];dsimp [x];rw [g.apply_symm_apply]
    have h2:dotProduct (castVec z) x=1 := by rw [←gz];dsimp [x];rw [g.apply_symm_apply]
    have hex:∃ v∈A,v≠u∧v≠z∧dotProduct (castVec v) x=1 := by
      by_contra! hn
      apply hr
      refine ⟨x,h1,h2,?_⟩
      intro v hv hvu hvz
      exact lt_of_le_of_ne (hy v hv) (hn v hv hvu hvz)
    obtain ⟨v,hv,hvu,hvz,he⟩:=hex
    simp only [Set.mem_iUnion]
    exact ⟨v,mem_filter.mpr ⟨hv,hvu,hvz⟩,he⟩
  have hnull:∀ v∈T,volume (Z v)=0 := by
    intro v hv
    obtain ⟨hvA,hvu,hvz⟩:=mem_filter.mp hv
    let f:=chartForm g v
    have htr:=chart_transversal A hstrict hu hz hvA hne hvu hvz g gu gz
    let L:(Fin k→ℝ)→ₗ[ℝ] ℝ:=dotProductBilin ℝ ℝ (chartU f)
    let C:=chartP f+chartQ f-1
    have he:Z v={y:Fin k→ℝ|L y+C=0} := by
      ext y
      have hh:=chart_linear f (1,1,y)
      change dotProduct (castVec v) (g.symm (1,1,y))=chartP f*1+(chartQ f*1+dotProduct (chartU f) y) at hh
      change dotProduct (castVec v) (g.symm (1,1,y))=1↔L y+C=0
      change _↔dotProduct (chartU f) y+(chartP f+chartQ f-1)=0
      rw [hh]
      constructor <;> intro h <;> linarith
    rw [he]
    apply affine_zero_measure L C
    by_cases hC:C=0
    · have hn:chartU f≠0 := by
        rcases htr with hh|hh
        · exact hh
        · exact (hh (by dsimp [C] at hC;linarith)).elim
      have hex:∃ i:Fin k,chartU f i≠0 := by
        by_contra! h
        exact hn (funext h)
      obtain ⟨i,hi⟩:=hex
      refine ⟨Pi.single i 1,?_⟩
      rw [hC,add_zero]
      change dotProduct (chartU f) (Pi.single i 1)≠0
      rw [dotProduct_single_one]
      exact hi
    · exact ⟨0,by rw [map_zero,zero_add];exact hC⟩
  apply measure_mono_null hsub
  rw [←Finset.set_biUnion_coe]
  exact (measure_biUnion_null_iff T.finite_toSet.countable).mpr hnull

#print axioms nonadjacent_section_null_fin
end DouaiBarycentric


