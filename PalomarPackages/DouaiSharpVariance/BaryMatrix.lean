module
public import FullCover

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix
variable {D:Type*} [Fintype D] [DecidableEq D]

noncomputable def fullEquiv (T:Finset (Finset (LV D))) (h:T.card=Fintype.card D) : D≃↥T :=
  Fintype.equivOfCardEq (by simp [h])

noncomputable def chainMatrix (T:Finset (Finset (LV D))) (h:T.card=Fintype.card D) : ZMat D :=
  fun i j=>bary (fullEquiv T h j).val i

omit [DecidableEq D] in
theorem chainMatrix_col (T:Finset (Finset (LV D))) (h:T.card=Fintype.card D) (j:D) :
    column (chainMatrix T h) j=bary (fullEquiv T h j).val := rfl

omit [DecidableEq D] in
theorem chainMatrix_rep (T:Finset (Finset (LV D))) (h:T.card=Fintype.card D) (c:RV D) :
    castMat (chainMatrix T h) *ᵥ c=chainMap T (fun f=>c ((fullEquiv T h).symm f)) := by
  ext i
  change (∑ j:D,(bary (fullEquiv T h j).val i:ℝ)*c j)=
    (∑ f:↥T,c ((fullEquiv T h).symm f) • castVec (bary f.val)) i
  rw [Finset.sum_apply]
  apply Fintype.sum_equiv (fullEquiv T h)
  intro j
  simp [castVec,mul_comm]

theorem GeneralFan.chainMatrix_det (F:GeneralFan D) {T:Finset (Finset (LV D))}
    (hT:T∈F.allChains) (h:T.card=Fintype.card D) :
    (chainMatrix T h).det≠0 := by
  have hi:LinearIndependent ℝ (castMat (chainMatrix T h)).col := by
    change LinearIndependent ℝ (fun j:D=>castVec (bary (fullEquiv T h j).val))
    exact (F.chain_independent_of_mem hT).comp _ (fullEquiv T h).injective
  classical
  let A:=castMat (chainMatrix T h)
  have hinj : Function.Injective A.mulVecLin := Matrix.mulVec_injective_iff.mpr hi
  have hsur := LinearMap.surjective_of_injective hinj
  choose w hw using (fun j:D=>hsur (fun i:D=>if i=j then 1 else 0))
  let B : Matrix D D ℝ := fun i j=>w j i
  have hm:A*B=1 := by
    ext i j
    have he:=congrFun (hw j) i
    exact he
  have hn:A.det≠0 := by
    intro he
    have hg:=congrArg Matrix.det hm
    rw [Matrix.det_mul,he,zero_mul,Matrix.det_one] at hg
    norm_num at hg
  change (castMat (chainMatrix T h)).det≠0 at hn
  rw [cast_det_eq] at hn
  exact_mod_cast hn

noncomputable def fullMatrix (F:GeneralFan D) (T:↥F.fullChains) : ZMat D :=
  chainMatrix T.val (mem_filter.mp T.property).2

noncomputable def GeneralFan.baryMatrices (F:GeneralFan D) : Finset (ZMat D) := by
  classical
  exact F.fullChains.attach.image (fullMatrix F)

theorem GeneralFan.bary_matrix_det (F:GeneralFan D) {A:ZMat D} (hA:A∈F.baryMatrices) :
    A.det≠0 := by
  classical
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hA
  exact F.chainMatrix_det (mem_filter.mp T.property).1 _

theorem GeneralFan.bary_matrix_cover (F:GeneralFan D) (x:RV D) :
    ∃ A∈F.baryMatrices,∃ c:RV D,(∀ j,0≤c j) ∧ castMat A *ᵥ c=x := by
  classical
  obtain ⟨T,hT,hx⟩ := F.full_chain_cover x
  obtain ⟨c,hc,hrep⟩ := hx
  have hcard := (mem_filter.mp hT).2
  let A := fullMatrix F ⟨T,hT⟩
  let d:RV D := fun j=>c (fullEquiv T hcard j).val
  have hA:A∈F.baryMatrices := mem_image.mpr ⟨⟨T,hT⟩,mem_attach _ _,rfl⟩
  refine ⟨A,hA,d,fun j=>hc _ (fullEquiv T hcard j).property,?_⟩
  change castMat (chainMatrix T hcard) *ᵥ d=x
  rw [chainMatrix_rep]
  have he:(fun f:↥T=>d ((fullEquiv T hcard).symm f))=(fun f:↥T=>c f.val) := by
    funext f;simp [d]
  rw [he,chainMap_eq,hrep]

/-- The coefficient of a baryray in a matrix equals the coefficient
of the originating face in its chain. -/
theorem GeneralFan.bary_matrix_coherent (F:GeneralFan D)
    {A B:ZMat D} (hA:A∈F.baryMatrices) (hB:B∈F.baryMatrices)
    (c d:RV D) (hc:∀ j,0≤c j) (hd:∀ j,0≤d j)
    (he:castMat A *ᵥ c=castMat B *ᵥ d) :
    ∀ v,measure A c v=measure B d v := by
  classical
  obtain ⟨T,_,rfl⟩ := mem_image.mp hA
  obtain ⟨U,_,rfl⟩ := mem_image.mp hB
  have hT := (mem_filter.mp T.property).1
  have hU := (mem_filter.mp U.property).1
  have hct := (mem_filter.mp T.property).2
  have hcu := (mem_filter.mp U.property).2
  obtain ⟨s,hs,hST⟩ := F.mem_chains.mp hT
  obtain ⟨z,hz,hUZ⟩ := F.mem_chains.mp hU
  let e:Finset (LV D)→ℝ := fun f=>if h:f∈T.val then c ((fullEquiv T.val hct).symm ⟨f,h⟩) else 0
  let g:Finset (LV D)→ℝ := fun f=>if h:f∈U.val then d ((fullEquiv U.val hcu).symm ⟨f,h⟩) else 0
  have hes:∀ f∈T.val,0≤e f := by intro f hf;simp [e,hf,hc]
  have hgs:∀ f∈U.val,0≤g f := by intro f hf;simp [g,hf,hd]
  have heq : ∑ f∈T.val,e f • castVec (bary f)=∑ f∈U.val,g f • castVec (bary f) := by
    change castMat (chainMatrix T.val hct) *ᵥ c=castMat (chainMatrix U.val hcu) *ᵥ d at he
    rw [chainMatrix_rep,chainMatrix_rep] at he
    rw [←chainMap_eq,←chainMap_eq]
    have h1:(fun f:↥T.val=>e f.val)=(fun f:↥T.val=>c ((fullEquiv T.val hct).symm f)) := by funext f;simp [e,f.property]
    have h2:(fun f:↥U.val=>g f.val)=(fun f:↥U.val=>d ((fullEquiv U.val hcu).symm f)) := by funext f;simp [g,f.property]
    rw [h1,h2,he]
  have hco:=F.chain_coeff_eq hs hz hST hUZ e g hes hgs heq
  intro v
  -- expression as finite sum over union of faces
  have hM : ∀ (R:↥F.fullChains) (k:RV D) (j:Finset (LV D)→ℝ),
      (∀ f:↥R.val,j f.val=k ((fullEquiv R.val (mem_filter.mp R.property).2).symm f)) →
      measure (fullMatrix F R) k v=∑ f∈R.val,if bary f=v then j f else 0 := by
    intro R k j hj
    unfold DouaiStellar.measure
    rw [←sum_attach R.val (fun f=>if bary f=v then j f else 0)]
    apply Fintype.sum_equiv (fullEquiv R.val (mem_filter.mp R.property).2)
    intro i
    rw [hj]
    simp [fullMatrix,chainMatrix_col]
    split <;> simp_all
  rw [hM T c e (fun f=>by simp [e,f.property]), hM U d g (fun f=>by simp [g,f.property])]
  have hsum (R:Finset (Finset (LV D))) (k:Finset (LV D)→ℝ) (hr:R⊆T.val∪U.val):
      ∑ f∈R,(if bary f=v then k f else 0)=
      ∑ f∈T.val∪U.val,(if bary f=v then if f∈R then k f else 0 else 0) := by
    rw [←sum_subset hr (fun f _ hf=>by simp [hf])]
    exact sum_congr rfl (fun f hf=>by simp [hf])
  rw [hsum T.val e subset_union_left,hsum U.val g subset_union_right]
  apply sum_congr rfl
  intro f _
  rw [hco f]

/-- A finite complete rational pointed fan admits an actual simplicial
integral matrix fan by barycentric subdivision. No simpliciality or
closed-cone coverage is assumed. -/
noncomputable def GeneralFan.barycentric (F:GeneralFan D) : MatrixFan D where
  cones := F.baryMatrices
  nonsingular := fun _ h=>F.bary_matrix_det h
  complete := F.bary_matrix_cover
  coherent := fun _ hA _ hB c d hc hd he=>F.bary_matrix_coherent hA hB c d hc hd he

#print axioms GeneralFan.barycentric
end DouaiBarycentric


