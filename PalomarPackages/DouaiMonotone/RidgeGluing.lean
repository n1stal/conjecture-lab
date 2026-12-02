module
public import RidgeNull

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

def polyBody (P:ReflexiveHV (Dim k)) : Set (RV (Dim k)) :=
  {x|∀ v∈P.normals,scalar (castVec v) x≤1}

def ridgeBody (P:ReflexiveHV (Dim k)) {u z:L k} (C:RidgeChart u z) : Set (Fin k→ℝ) :=
  {y|C.real.symm (1,0,y)∈polyBody P}

/-- The entire actual ridge is covered by full smooth wall cells
in one fixed saturated tangent lattice chart. -/
theorem ridgeBody_eq_union (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    {u z:L k} (hu:u∈P.normals) (hz:z∈P.normals)
    (hstrictu:FacetStrict P u) (hstrictz:FacetStrict P z)
    (hne:u≠z) (hr:RidgeStrict P u z) (C:RidgeChart u z) :
    ridgeBody P C=⋃ f∈fullShared P F u z,ridgeCell C f := by
  ext y
  let x:RV (Dim k):=C.real.symm (1,0,y)
  have h1:scalar (castVec u) x=1 := by
    rw [←C.first_real]
    dsimp [x]
    rw [C.real.apply_symm_apply]
  have h2:scalar (castVec z) x=1 := by
    rw [C.second_real]
    dsimp [x]
    rw [C.real.apply_symm_apply]
    simp
  constructor
  · intro hy
    have hxu:x∈MaxDomain P u:=by intro v hv;rw [h1];exact hy v hv
    have hxz:x∈MaxDomain P z:=by intro v hv;rw [h2];exact hy v hv
    obtain ⟨f,hf,hxf⟩:=fullShared_cover P F hray hprof hu hz hstrictu hstrictz hne hr hxu hxz
    simp only [Set.mem_iUnion]
    exact ⟨f,hf,hxf⟩
  · intro hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨f,hf,hxf⟩:=hy
    obtain ⟨N,hfu,hfz⟩:=fullShared_is_wall P F hf
    have hxs:x∈coneS (insert N.left f):=inCone_mono (subset_insert _ _) hxf
    have hmax:=normalProfile_scalar_max P hfu hxs
    intro v hv
    change scalar (castVec v) x≤1
    exact (hmax v hv).trans_eq h1

/-- Full exact weighted ridge volume gluing: no measure-zero overlap
or simplex-volume assumption remains. -/
theorem ridgeBody_normalized_volume (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    {u z:L k} (hu:u∈P.normals) (hz:z∈P.normals)
    (hstrictu:FacetStrict P u) (hstrictz:FacetStrict P z)
    (hne:u≠z) (hr:RidgeStrict P u z) (C:RidgeChart u z) :
    (k.factorial:ℝ)*(volume (ridgeBody P C)).toReal=
      ∑ f∈fullShared P F u z,∏ r∈f,(P.heightZ r:ℝ)⁻¹ := by
  rw [ridgeBody_eq_union P F hray hprof hu hz hstrictu hstrictz hne hr C]
  have hdisj:((fullShared P F u z:Set (Finset (L k)))).Pairwise
      (Function.onFun (AEDisjoint (volume:Measure (Fin k→ℝ))) (ridgeCell C)) := by
    intro f hf g hg hfg
    exact ridgeCells_null_inter P F hray hne C hf hg hfg
  have hm:∀ f∈fullShared P F u z,NullMeasurableSet (ridgeCell C f) volume := by
    intro f hf
    obtain ⟨N,hfu,hfz⟩:=fullShared_is_wall P F hf
    exact (ridgeCell_closed F hray N C).measurableSet.nullMeasurableSet
  rw [measure_biUnion_finset₀ hdisj hm]
  rw [ENNReal.toReal_sum (fun f hf=>by
    obtain ⟨N,hfu,hfz⟩:=fullShared_is_wall P F hf
    exact ridgeCell_finite P F hray N (mem_filter.mp hf).2 hfu hfz hne C),mul_sum]
  apply sum_congr rfl
  intro f hf
  obtain ⟨N,hfu,hfz⟩:=fullShared_is_wall P F hf
  exact ridgeCell_normalized_volume P F hray N (mem_filter.mp hf).2 hfu hfz hne C

#print axioms ridgeBody_eq_union
#print axioms ridgeBody_normalized_volume
end DouaiBarycentric


