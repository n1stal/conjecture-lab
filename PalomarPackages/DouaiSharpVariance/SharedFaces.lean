module
public import RidgeSpace

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix Classical
variable {k:Nat}

def RidgeStrict (P:ReflexiveHV (Dim k)) (u z:L k) : Prop :=
  ∃ y:RV (Dim k),scalar (castVec u) y=1 ∧ scalar (castVec z) y=1 ∧
    ∀ v∈P.normals,v≠u→v≠z→scalar (castVec v) y<1

noncomputable def sharedFaces (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (u z:L k) : Finset (Finset (L k)) :=
  (((F.maxCones).filter (fun s=>NormalProfile P s u)) ×ˢ
      ((F.maxCones).filter (fun t=>NormalProfile P t z))).image (fun p=>p.1∩p.2)

theorem mem_sharedFaces (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (u z:L k) (f:Finset (L k)) :
    f∈sharedFaces P F u z ↔ ∃ s∈F.maxCones,∃ t∈F.maxCones,
      NormalProfile P s u ∧ NormalProfile P t z ∧ f=s∩t := by
  unfold sharedFaces
  constructor
  · rintro hf
    obtain ⟨⟨s,t⟩,h,he⟩:=mem_image.mp hf
    obtain ⟨hs,ht⟩:=mem_product.mp h
    exact ⟨s,(mem_filter.mp hs).1,t,(mem_filter.mp ht).1,(mem_filter.mp hs).2,(mem_filter.mp ht).2,he.symm⟩
  · rintro ⟨s,hs,t,ht,hu,hz,rfl⟩
    exact mem_image.mpr ⟨(s,t),mem_product.mpr ⟨mem_filter.mpr ⟨hs,hu⟩,mem_filter.mpr ⟨ht,hz⟩⟩,rfl⟩

theorem sharedFaces_eq_values (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    {u z:L k} {f:Finset (L k)} (hf:f∈sharedFaces P F u z) :
    ∀ r∈f,dotI u r=dotI z r := by
  obtain ⟨s,hs,t,ht,hp,hq,rfl⟩:= (mem_sharedFaces P F u z f).mp hf
  intro r hr
  rw [←hp.2 r (mem_inter.mp hr).1,←hq.2 r (mem_inter.mp hr).2]

theorem sharedFaces_card (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {u z:L k} (hne:u≠z)
    {f:Finset (L k)} (hf:f∈sharedFaces P F u z) :
    f.card≤k+1 := by
  obtain ⟨s,hs,t,ht,hp,hq,rfl⟩:= (mem_sharedFaces P F u z f).mp hf
  have hst:s≠t := fun he=>hne (normalProfile_unique P F hray hs hp (he.symm ▸ hq))
  have hne':s∩t≠s := by
    intro he
    have hsub':s⊆t := by rw [←he];exact inter_subset_right
    apply hst
    exact eq_of_subset_of_card_le hsub' (by rw [F.card s hs,F.card t ht])
  have hlt:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,hne'⟩)
  rw [F.card s hs] at hlt
  omega

noncomputable def fullShared (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (u z:L k) : Finset (Finset (L k)) :=
  (sharedFaces P F u z).filter (fun f=>f.card=k+1)

theorem fullShared_is_wall (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    {u z:L k} {f:Finset (L k)} (hf:f∈fullShared P F u z) :
    ∃ N:WallNeighbors F f,
      NormalProfile P (insert N.left f) u∧NormalProfile P (insert N.right f) z := by
  have hc: f.card=k+1 := (mem_filter.mp hf).2
  obtain ⟨s,hs,t,ht,hp,hq,he⟩:= (mem_sharedFaces P F u z f).mp (mem_filter.mp hf).1
  have hfs:f⊆s:=he.symm ▸ inter_subset_left
  have hft:f⊆t:=he.symm ▸ inter_subset_right
  obtain ⟨a,ha,hea⟩:=wall_one_extra F hs hfs hc
  obtain ⟨b,hb,heb⟩:=wall_one_extra F ht hft hc
  have hab:a≠b := by
    intro h
    have hh:a∈s∩t := mem_inter.mpr ⟨hea.symm ▸ mem_insert_self _ _,heb.symm ▸ (h.symm ▸ mem_insert_self _ _)⟩
    rw [←he] at hh
    exact ha hh
  let N:WallNeighbors F f:=⟨a,b,ha,hb,hab,hea ▸ hs,heb ▸ ht⟩
  exact ⟨N,hea ▸ hp,heb ▸ hq⟩

theorem strictRidgePoint_mem (P:ReflexiveHV (Dim k)) {u z:L k}
    (_hu:u∈P.normals) (_hz:z∈P.normals) (hstrict:RidgeStrict P u z) :
    ∃ y:ridgeSpace u z,∀ v∈P.normals,v≠u→v≠z→scalar (castVec v) y.val<scalar (castVec u) y.val := by
  obtain ⟨y,hy,hz',hys⟩:=hstrict
  refine ⟨⟨y,(ridgeSpace_mem u z y).mpr (hy.trans hz'.symm)⟩,?_⟩
  simpa [hy] using hys

def StrictRidgeDomain (P:ReflexiveHV (Dim k)) (u z:L k) : Set (ridgeSpace u z) :=
  {x|∀ v∈P.normals,v≠u→v≠z→scalar (castVec v) x.val<scalar (castVec u) x.val}

theorem scalar_continuous (u:RV (Dim k)) : Continuous (scalar u) := by
  unfold scalar
  exact continuous_finsetSum _ (fun i _=>continuous_const.mul (continuous_apply i))

theorem strictRidgeDomain_open (P:ReflexiveHV (Dim k)) (u z:L k) :
    IsOpen (StrictRidgeDomain P u z) := by
  let T:=P.normals.filter (fun v=>v≠u∧v≠z)
  have he:StrictRidgeDomain P u z =
      ⋂ v∈T,{x:ridgeSpace u z|scalar (castVec v) x.val<scalar (castVec u) x.val} := by
    ext x
    simp [StrictRidgeDomain,T,and_imp]
  rw [he]
  exact isOpen_biInter_finset (fun v _=>isOpen_lt
    ((scalar_continuous _).comp continuous_subtype_val)
    ((scalar_continuous _).comp continuous_subtype_val))

theorem strictRidgeDomain_common (P:ReflexiveHV (Dim k)) {u z:L k}
    {x:ridgeSpace u z} (hx:x∈StrictRidgeDomain P u z) :
    x.val∈MaxDomain P u ∧ x.val∈MaxDomain P z := by
  have hEq:scalar (castVec u) x.val=scalar (castVec z) x.val :=
    (ridgeSpace_mem u z x.val).mp x.property
  have hu:x.val∈MaxDomain P u := by
    intro v hv
    by_cases he:v=u
    · simp [he]
    by_cases hz:v=z
    · rw [hz,←hEq]
    exact (hx v hv he hz).le
  exact ⟨hu,fun v hv=>by rw [←hEq];exact hu v hv⟩

#print axioms fullShared_is_wall
#print axioms strictRidgeDomain_open
end DouaiBarycentric


