module
public import SharedFaces

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {k:Nat}

/-- The actual common radial domain of adjacent facets is tiled by
the full codimension-one smooth wall cones. Boundary points are
included. Finite lower-dimensional faces cannot cover any nonempty
relative open subset of the ridge hyperplane. -/
theorem fullShared_cover (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    {u z:L k} (hu:u∈P.normals) (hz:z∈P.normals)
    (hstrictu:FacetStrict P u) (hstrictz:FacetStrict P z)
    (hne:u≠z) (hridge:RidgeStrict P u z)
    {x:RV (Dim k)} (hxu:x∈MaxDomain P u) (hxz:x∈MaxDomain P z) :
    ∃ f∈fullShared P F u z,x∈coneS f := by
  let W:=fullShared P F u z
  let S:Finset (Finset (L k)):=(sharedFaces P F u z).filter (fun f=>f.card≤k)
  let B:Set (ridgeSpace u z):=⋃ f∈W,{x:ridgeSpace u z|x.val∈coneS f}
  let A:Set (ridgeSpace u z):=⋃ f∈S,{x:ridgeSpace u z|x.val∈coneS f}
  have hB:IsClosed B := by
    unfold B
    apply isClosed_biUnion_finset
    intro f hf
    obtain ⟨s,hs,t,ht,hp,hq,he⟩:=(mem_sharedFaces P F u z f).mp (mem_filter.mp hf).1
    have hsub:f⊆s:=he.symm ▸ inter_subset_left
    exact (subCone_closed F hray hs hsub).preimage continuous_subtype_val
  have hA:IsNowhereDense A := by
    unfold A
    apply IsNowhereDense.biUnion
    intro f hf
    exact small_cone_nowhere_ridge hne f (mem_filter.mp hf).2
      (sharedFaces_eq_values P F (mem_filter.mp hf).1)
  have hsub:StrictRidgeDomain P u z∩Bᶜ⊆A := by
    intro y hy
    have hh:=strictRidgeDomain_common P hy.1
    obtain ⟨s,hs,t,ht,hsp,htp,hcard,hys⟩:=
      intersect_profile_cover P F hray hprof hu hz hstrictu hstrictz hne hh.1 hh.2
    have hmem:s∩t∈sharedFaces P F u z:=(mem_sharedFaces P F u z _).mpr ⟨s,hs,t,ht,hsp,htp,rfl⟩
    have hsmall:(s∩t).card≤k := by
      by_contra! h
      have he:(s∩t).card=k+1 := by omega
      apply hy.2
      simp only [B,Set.mem_iUnion,Set.mem_ofPred_eq]
      exact ⟨s∩t,mem_filter.mpr ⟨hmem,he⟩,hys⟩
    simp only [A,Set.mem_iUnion,Set.mem_ofPred_eq]
    exact ⟨s∩t,mem_filter.mpr ⟨hmem,hsmall⟩,hys⟩
  have hopen:IsOpen (StrictRidgeDomain P u z∩Bᶜ):=
    (strictRidgeDomain_open P u z).inter hB.isOpen_compl
  have hempty:StrictRidgeDomain P u z∩Bᶜ=∅ := by
    have hh:=hA.mono hsub
    unfold IsNowhereDense at hh
    have hmon:=interior_mono (subset_closure : StrictRidgeDomain P u z∩Bᶜ⊆closure (StrictRidgeDomain P u z∩Bᶜ))
    rw [hopen.interior_eq,hh] at hmon
    exact Set.eq_empty_of_subset_empty hmon
  by_contra! hn
  have hxEq:scalar (castVec u) x=scalar (castVec z) x:=le_antisymm (hxz u hu) (hxu z hz)
  let x0:ridgeSpace u z:=⟨x,(ridgeSpace_mem u z x).mpr hxEq⟩
  have hxB:x0∉B := by
    intro hx
    simp only [B,Set.mem_iUnion,Set.mem_ofPred_eq] at hx
    obtain ⟨f,hf,hxf⟩:=hx
    exact hn f hf hxf
  obtain ⟨y,hy⟩:=strictRidgePoint_mem P hu hz hridge
  let p : ℝ → ridgeSpace u z:=fun t=>x0+t • y
  have hp:Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  have hpopen:IsOpen (p⁻¹'Bᶜ):=hB.isOpen_compl.preimage hp
  have hzero:(0:ℝ)∈p⁻¹' Bᶜ:=by simpa [p] using hxB
  obtain ⟨δ,hδ,hball⟩:=Metric.isOpen_iff.mp hpopen 0 hzero
  let t:=δ/2
  have ht:0<t:=by dsimp [t];linarith
  have hb:t∈Metric.ball 0 δ := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht];dsimp [t];linarith
  have hout:p t∈Bᶜ:=hball hb
  have hstrict:p t∈StrictRidgeDomain P u z := by
    intro v hv hne' hnz
    change scalar (castVec v) (x+t • y.val)<scalar (castVec u) (x+t • y.val)
    rw [scalar_add,scalar_add,scalar_smul,scalar_smul]
    exact add_lt_add_of_le_of_lt (hxu v hv) (mul_lt_mul_of_pos_left (hy v hv hne' hnz) ht)
  have hh:p t∈StrictRidgeDomain P u z∩Bᶜ:=⟨hstrict,hout⟩
  rw [hempty] at hh
  exact hh

#print axioms fullShared_cover
end DouaiBarycentric


