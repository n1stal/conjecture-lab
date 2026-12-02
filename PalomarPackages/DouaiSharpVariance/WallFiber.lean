module
public import TopFiber

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

theorem starRay_wall_iff (F:Fan (L k) k) (rho:↥(ridges F)) (i:L k) :
    i∈originalStarRays F rho.val↔i∉rho.val∧insert i rho.val∈walls F := by
  unfold originalStarRays
  constructor
  · intro h
    obtain ⟨hmem,hn⟩:=mem_sdiff.mp h
    obtain ⟨s,hs,hi⟩:=mem_biUnion.mp hmem
    obtain ⟨hs,hsub⟩:=mem_filter.mp hs
    have hc:=((mem_ridges F rho.val).mp rho.property).1
    refine ⟨hn,(mem_walls F _).mpr ⟨?_,s,hs,?_⟩⟩
    · rw [card_insert_of_notMem hn,hc]
    · intro r hr
      rcases mem_insert.mp hr with rfl|hr
      · exact hi
      · exact hsub hr
  · rintro ⟨hn,hw⟩
    obtain ⟨hc,s,hs,hsub⟩:=(mem_walls F _).mp hw
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨hs,fun r hr=>hsub (mem_insert_of_mem hr)⟩,
      hsub (mem_insert_self _ _)⟩,hn⟩

/-- The entire wall deletion fiber over codimension-two face is
canonically indexed by rays of its genuine quotient star. -/
theorem wall_fiber_sum (F:Fan (L k) k) (rho:↥(ridges F)) {M:Type*}
    [AddCommMonoid M] (f:Finset (L k)→L k→M) :
    (∑ t:↥(walls F),∑ i∈t.val.filter (fun i=>delWall F t i=rho),f t.val i)=
      ∑ i∈originalStarRays F rho.val,f (insert i rho.val) i := by
  let A:=F.maxCones.biUnion id
  have hsub:∀ t:↥(walls F),t.val⊆A := by
    intro t i hi
    obtain ⟨_,s,hs,hst⟩:=(mem_walls F t.val).mp t.property
    exact mem_biUnion.mpr ⟨s,hs,hst hi⟩
  have hray:originalStarRays F rho.val⊆A := by
    intro i hi
    obtain ⟨hn,hw⟩:=(starRay_wall_iff F rho i).mp hi
    exact hsub ⟨insert i rho.val,hw⟩ (mem_insert_self _ _)
  have he:∀ t:↥(walls F),∑ i∈t.val.filter (fun i=>delWall F t i=rho),f t.val i=
      ∑ i∈A,if i∈t.val∧delWall F t i=rho then f t.val i else 0 := by
    intro t
    rw [sum_filter]
    rw [←sum_subset (hsub t) (fun i _ hi=>by simp [hi])]
    apply sum_congr rfl
    intro i hi
    simp [hi]
  simp_rw [he]
  rw [sum_comm]
  have hsum:∀ i:L k,(∑ t:↥(walls F),if i∈t.val∧delWall F t i=rho then f t.val i else 0)=
      if i∈originalStarRays F rho.val then f (insert i rho.val) i else 0 := by
    intro i
    by_cases h:i∈originalStarRays F rho.val
    · rw [ite_eq_left h]
      obtain ⟨hnot,hw⟩:=(starRay_wall_iff F rho i).mp h
      let t:↥(walls F):=⟨insert i rho.val,hw⟩
      have hi:i∈t.val:=mem_insert_self _ _
      have ht:delWall F t i=rho:=(delWall_eq_iff F t rho hi).mpr ⟨rfl,hnot⟩
      rw [sum_eq_single t]
      · simp [hi,ht,t]
      · intro s _ hs
        apply ite_eq_right
        rintro ⟨hsi,hdel⟩
        apply hs
        apply Subtype.ext
        exact ((delWall_eq_iff F s rho hsi).mp hdel).1
      · simp
    · rw [ite_eq_right h]
      apply sum_eq_zero
      intro t _
      apply ite_eq_right
      rintro ⟨hi,he⟩
      obtain ⟨hEq,hnot⟩:=(delWall_eq_iff F t rho hi).mp he
      exact h ((starRay_wall_iff F rho i).mpr ⟨hnot,hEq ▸ t.property⟩)
  simp_rw [hsum]
  symm
  rw [←sum_subset hray (fun i _ hi=>by simp [hi])]
  apply sum_congr rfl
  intro i hi
  simp [hi]

theorem wall_fiber_count (F:Fan (L k) k) (rho:↥(ridges F)) :
    (∑ t:↥(walls F),∑ _i∈t.val.filter (fun i=>delWall F t i=rho),(1:ℚ))=
      ((originalStarRays F rho.val).card:ℚ) := by
  rw [wall_fiber_sum F rho (fun _ _=>(1:ℚ))]
  simp

theorem wall_fiber_coeff (F:Fan (L k) k) (rho:↥(ridges F)) :
    (∑ t:↥(walls F),∑ i∈t.val.filter (fun i=>delWall F t i=rho),(wallCoefficient F t.val i:ℚ))=
      3*((originalStarRays F rho.val).card:ℚ)-12 := by
  rw [wall_fiber_sum F rho (fun t i=>(wallCoefficient F t i:ℚ))]
  obtain ⟨hc,hcont⟩:=(mem_ridges F rho.val).mp rho.property
  exact_mod_cast canonical_quotient_star_sum F rho.val hc hcont

#print axioms wall_fiber_sum
#print axioms wall_fiber_coeff
end DouaiBarycentric


