module
public import ConeGeometry

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {k:Nat}

def MaxDomain (P:ReflexiveHV (Dim k)) (u:L k) : Set (RV (Dim k)) :=
  {x|∀ z∈P.normals,scalar (castVec z) x≤scalar (castVec u) x}

theorem scalar_add {D:Type*} [Fintype D] (a x y:RV D) :
    scalar a (x+y)=scalar a x+scalar a y := by
  unfold scalar
  simp [mul_add,sum_add_distrib]

/-- Each original facet's entire radial cone, including its
boundary, is covered by maximum cones carrying that very profile.
Strict witnesses and closed finite unions yield the boundary case. -/
theorem profile_cover (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    {u:L k} (hu:u∈P.normals) (hstrict:FacetStrict P u)
    {x:RV (Dim k)} (hx:x∈MaxDomain P u) :
    ∃ s∈F.maxCones,NormalProfile P s u ∧ x∈coneS s := by
  let T:=F.maxCones.filter (fun s=>NormalProfile P s u)
  let B:Set (RV (Dim k)):=⋃ s∈T,coneS s
  have hclosed:IsClosed B := by
    unfold B
    exact isClosed_biUnion_finset (fun s hs=>fanCone_closed F hray (mem_filter.mp hs).1)
  by_contra! hn
  have hnot:x∉B := by
    intro h
    simp only [B,Set.mem_iUnion] at h
    obtain ⟨s,hs,hxs⟩:=h
    exact hn s (mem_filter.mp hs).1 (mem_filter.mp hs).2 hxs
  obtain ⟨y,hy,hys⟩:=hstrict
  let f:ℝ→RV (Dim k):=fun t=>x+t • y
  have hf:Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hopen:IsOpen (f ⁻¹' Bᶜ) := hclosed.isOpen_compl.preimage hf
  have hzero:(0:ℝ)∈f ⁻¹' Bᶜ := by simpa [f] using hnot
  obtain ⟨δ,hδ,hball⟩:=Metric.isOpen_iff.mp hopen 0 hzero
  let t:=δ/2
  have ht:0<t := by dsimp [t];linarith
  have hb:t∈Metric.ball 0 δ := by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht];dsimp [t];linarith
  have hout:f t∉B := hball hb
  obtain ⟨s,hs,hfs⟩:=fanCone_cover F hray (f t)
  obtain ⟨z,hz⟩:=hprof s hs
  have he:z=u := by
    by_contra hne
    have hzmax:=normalProfile_scalar_max P hz hfs u hu
    have hxu:=hx z hz.1
    have hys' := hys z hz.1 hne
    change scalar (castVec u) (x+t • y)≤scalar (castVec z) (x+t • y) at hzmax
    rw [scalar_add,scalar_add,scalar_smul,scalar_smul,hy,mul_one] at hzmax
    nlinarith only [hzmax,hxu,mul_lt_mul_of_pos_left hys' ht]
  subst z
  apply hout
  simp only [B,Set.mem_iUnion]
  exact ⟨s,mem_filter.mpr ⟨hs,hz⟩,hfs⟩

/-- A smooth fan's two maximal cones intersect exactly in their
common ray face, not merely in a subset of it. -/
theorem maxCone_inter (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    {s t:Finset (L k)} (hs:s∈F.maxCones) (ht:t∈F.maxCones) :
    coneS s∩coneS t=coneS (s∩t) := by
  ext x
  constructor
  · rintro ⟨⟨c,hc⟩,⟨d,hd⟩⟩
    have he:combo F.ray s c=combo F.ray t d := by
      rw [←rep_eq_combo F hray,←rep_eq_combo F hray,hc.2,hd.2]
    refine ⟨c,⟨fun r hr=>hc.1 r (mem_inter.mp hr).1,?_⟩⟩
    rw [rep_restrict s (s∩t) inter_subset_left c (fun r hr hn=>?_),hc.2]
    by_contra hne
    have hp:0<c r:=lt_of_le_of_ne (hc.1 r hr) (Ne.symm hne)
    exact hn (mem_inter.mpr ⟨hr,F.intersection s hs t ht c d hc.1 hd.1 he r hr hp⟩)
  · intro hx
    exact ⟨inCone_mono inter_subset_left hx,inCone_mono inter_subset_right hx⟩

/-- Every point in the common radial domain of two different facets
belongs to a shared face of two smooth maximal cones carrying those
profiles. -/
theorem intersect_profile_cover (P:ReflexiveHV (Dim k))
    (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    (hprof:∀ s∈F.maxCones,∃ z,NormalProfile P s z)
    {u v:L k} (hu:u∈P.normals) (hv:v∈P.normals)
    (hstrictu:FacetStrict P u) (hstrictv:FacetStrict P v)
    (hne:u≠v) {x:RV (Dim k)}
    (hxu:x∈MaxDomain P u) (hxv:x∈MaxDomain P v) :
    ∃ s∈F.maxCones,∃ t∈F.maxCones,
      NormalProfile P s u ∧ NormalProfile P t v ∧
      (s∩t).card≤k+1 ∧ x∈coneS (s∩t) := by
  obtain ⟨s,hs,hsp,hxs⟩:=profile_cover P F hray hprof hu hstrictu hxu
  obtain ⟨t,ht,htp,hxt⟩:=profile_cover P F hray hprof hv hstrictv hxv
  have hst:s≠t := by
    intro he
    exact hne (normalProfile_unique P F hray hs hsp (he.symm ▸ htp))
  have hcard:(s∩t).card≤k+1 := by
    have hsub:s∩t⊆s:=inter_subset_left
    have hne':s∩t≠s := by
      intro he
      have hsub':s⊆t := by rw [←he];exact inter_subset_right
      apply hst
      exact eq_of_subset_of_card_le hsub' (by rw [F.card s hs,F.card t ht])
    have hlt:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne'⟩)
    rw [F.card s hs] at hlt
    omega
  refine ⟨s,hs,t,ht,hsp,htp,hcard,?_⟩
  rw [←maxCone_inter F hray hs ht]
  exact ⟨hxs,hxt⟩

#print axioms profile_cover
#print axioms intersect_profile_cover
end DouaiBarycentric


