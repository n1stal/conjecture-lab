module
public import GeneralRefinement

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- A complete finite integral H/V description of a lattice polytope
containing the origin in its interior, with facets at lattice distance
one. The H/V field states that the two genuine descriptions coincide,
using convex coefficients; no fan coverage axiom is included. -/
structure ReflexiveHV (D:Type*) [Fintype D] [DecidableEq D] where
  vertices:Finset (LV D)
  normals:Finset (LV D)
  normals_nonempty:normals.Nonempty
  vertex_bound:∀ u∈normals,∀ v∈vertices,scalar (castVec u) (castVec v)≤1
  hv:∀ x:RV D,(∀ u∈normals,scalar (castVec u) x≤1)→
    ∃ c:LV D→ℝ,Feasible vertices x c ∧ ∑ v∈vertices,c v=1

noncomputable def facet (P:ReflexiveHV D) (u:LV D) : Finset (LV D) :=
  P.vertices.filter fun v=>scalar (castVec u) (castVec v)=1

theorem mem_facet {P:ReflexiveHV D} {u v:LV D} :
    v∈facet P u ↔ v∈P.vertices ∧ scalar (castVec u) (castVec v)=1 := by
  classical
  exact mem_filter

omit [DecidableEq D] in
theorem scalar_smul (l x:RV D) (t:ℝ) : scalar l (t • x)=t*scalar l x := by
  unfold scalar
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

/-- Boundedness in each coordinate follows from the finite V-description. -/
theorem ReflexiveHV.coordinate_bound (P:ReflexiveHV D) {x:RV D}
    (hx:∀ u∈P.normals,scalar (castVec u) x≤1) (i:D) :
    |x i|≤∑ v∈P.vertices, |(v i:ℝ)| := by
  obtain ⟨c,hc,hsum⟩ := P.hv x hx
  have hle:∀ v∈P.vertices,c v≤1 := by
    intro v hv
    rw [←hsum]
    exact single_le_sum (fun w hw=>hc.1 w hw) hv
  rw [←hc.2]
  change |∑ v∈P.vertices,c v*(v i:ℝ)|≤_
  calc
    _ ≤ ∑ v∈P.vertices,|c v*(v i:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro v hv
      rw [abs_mul,abs_of_nonneg (hc.1 v hv)]
      simpa using mul_le_mul_of_nonneg_right (hle v hv) (abs_nonneg (v i:ℝ))

/-- Every nonzero direction has positive pairing with some normal,
derived solely from the bounded V-description. -/
theorem ReflexiveHV.positive_normal (P:ReflexiveHV D) {x:RV D} (hn:x≠0) :
    ∃ u∈P.normals,0<scalar (castVec u) x := by
  classical
  by_contra! hb
  have hxi : ∃ i:D,x i≠0 := by
    by_contra! h
    apply hn
    funext i
    exact h i
  obtain ⟨i,hi⟩ := hxi
  let B : ℝ := ∑ v∈P.vertices,|(v i:ℝ)|
  have hBn:0≤B := sum_nonneg fun _ _=>abs_nonneg _
  let t:ℝ := (B+1)/|x i|
  have ht:0<t := div_pos (by linarith) (abs_pos.mpr hi)
  have hx:∀ u∈P.normals,scalar (castVec u) (t • x)≤1 := by
    intro u hu
    rw [scalar_smul]
    have hh:=mul_nonpos_of_nonneg_of_nonpos ht.le (hb u hu)
    linarith
  have hh := P.coordinate_bound hx i
  change |t*x i|≤B at hh
  rw [abs_mul,abs_of_nonneg ht.le] at hh
  have he : t*|x i|=B+1 := by
    unfold t
    field_simp
  rw [he] at hh
  linarith

/-- The face-at-equality support criterion for a convex combination. -/
theorem ReflexiveHV.equality_support (P:ReflexiveHV D) {u:LV D}
    (hu:u∈P.normals) {x:RV D} {c:LV D→ℝ} (hc:Feasible P.vertices x c)
    (hsum:∑ v∈P.vertices,c v=scalar (castVec u) x) :
    ∀ v∈P.vertices,0<c v→v∈facet P u := by
  intro v hv hpos
  have hsum' : ∑ w∈P.vertices,c w*(1-scalar (castVec u) (castVec w))=0 := by
    simp_rw [mul_sub,mul_one]
    rw [sum_sub_distrib,hsum,←scalar_rep,hc.2,sub_self]
  have hn:∀ w∈P.vertices,0≤c w*(1-scalar (castVec u) (castVec w)) :=
    fun w hw=>mul_nonneg (hc.1 w hw) (sub_nonneg.mpr (P.vertex_bound u hu w hw))
  have hh := single_le_sum hn hv
  rw [hsum'] at hh
  have he:=le_antisymm hh (hn v hv)
  have hs : scalar (castVec u) (castVec v)=1 := by
    rcases mul_eq_zero.mp he with h|h
    · exact (ne_of_gt hpos h).elim
    · linarith
  exact mem_facet.mpr ⟨hv,hs⟩

/-- The cone over a facet supports exactly its vertices on that facet. -/
theorem ReflexiveHV.facet_scalar (P:ReflexiveHV D) (u:LV D) {x:RV D}
    {c:LV D→ℝ} (hc:Feasible (facet P u) x c) :
    scalar (castVec u) x=∑ v∈facet P u,c v := by
  rw [←hc.2,scalar_rep]
  exact sum_congr rfl (fun v hv=>by rw [(mem_facet.mp hv).2,mul_one])

theorem ReflexiveHV.other_scalar_le (P:ReflexiveHV D) {u z:LV D}
    (hz:z∈P.normals) {x:RV D} {c:LV D→ℝ} (hc:Feasible (facet P u) x c) :
    scalar (castVec z) x≤scalar (castVec u) x := by
  rw [P.facet_scalar u hc,←hc.2,scalar_rep]
  apply sum_le_sum
  intro v hv
  simpa using mul_le_mul_of_nonneg_left (P.vertex_bound z hz v (mem_facet.mp hv).1) (hc.1 v hv)

/-- Actual radial facet cones satisfy the common-face support-exclusion
axiom; it is derived from the H/V geometry, not assumed. -/
theorem ReflexiveHV.cone_intersection (P:ReflexiveHV D) {u z:LV D}
    (hu:u∈P.normals) (hz:z∈P.normals) {x:RV D} {c d:LV D→ℝ}
    (hc:Feasible (facet P u) x c) (hd:Feasible (facet P z) x d) :
    ∀ v∈facet P u,0<c v→v∈facet P z := by
  classical
  have hEq:=le_antisymm (P.other_scalar_le hu hd) (P.other_scalar_le hz hc)
  have hsub:facet P u⊆P.vertices := filter_subset _ _
  let e:LV D→ℝ:=fun w=>if w∈facet P u then c w else 0
  have he:Feasible P.vertices x e := by
    constructor
    · intro w hw
      dsimp [e]
      split
      · exact hc.1 w ‹_›
      · norm_num
    · dsimp [e]
      rw [rep_extend _ _ hsub,hc.2]
  have hs:∑ w∈P.vertices,e w=scalar (castVec z) x := by
    dsimp [e]
    rw [←sum_filter]
    have hfilter:P.vertices.filter (fun w=>w∈facet P u)=facet P u := by
      ext w
      exact mem_filter.trans ⟨And.right,fun hw=>⟨hsub hw,hw⟩⟩
    rw [hfilter,←P.facet_scalar u hc,hEq]
  intro v hv hpos
  exact P.equality_support hz he hs v (hsub hv) (by simp [e,hv,hpos])

theorem ReflexiveHV.facet_cover (P:ReflexiveHV D) (x:RV D) :
    ∃ u∈P.normals,InCone (facet P u) x := by
  classical
  by_cases hzero:x=0
  · obtain ⟨u,hu⟩ := P.normals_nonempty
    refine ⟨u,hu,fun _=>0,⟨fun _ _=>le_rfl,?_⟩⟩
    rw [hzero]
    ext i
    simp [rep]
  obtain ⟨u,hu,hmax⟩ := exists_max_image P.normals (fun w=>scalar (castVec w) x) P.normals_nonempty
  obtain ⟨z,hz,hp⟩ := P.positive_normal hzero
  let M:=scalar (castVec u) x
  have hM:0<M := lt_of_lt_of_le hp (hmax z hz)
  let y:RV D := M⁻¹ • x
  have hy:∀ z∈P.normals,scalar (castVec z) y≤1 := by
    intro z hz
    rw [show y=M⁻¹ • x from rfl,scalar_smul,←div_eq_inv_mul]
    exact (div_le_iff₀ hM).mpr (by simpa using hmax z hz)
  have hye:scalar (castVec u) y=1 := by
    rw [show y=M⁻¹ • x from rfl,scalar_smul,←div_eq_inv_mul]
    exact div_self (ne_of_gt hM)
  obtain ⟨c,hc,hsum⟩ := P.hv y hy
  have hsup := P.equality_support hu hc (hsum.trans hye.symm)
  have hsub:facet P u⊆P.vertices:=filter_subset _ _
  have hrestrict:rep (facet P u) c=y := by
    rw [rep_restrict P.vertices (facet P u) hsub c (fun v hv hn=>by
      by_contra hh
      have hp := lt_of_le_of_ne (hc.1 v hv) (Ne.symm hh)
      exact hn (hsup v hv hp)),hc.2]
  let d:LV D→ℝ := fun v=>M*c v
  refine ⟨u,hu,d,⟨fun v hv=>mul_nonneg hM.le (hc.1 v (hsub hv)),?_⟩⟩
  have heq:rep (facet P u) d=M • rep (facet P u) c := by
    ext i
    simp only [rep,d,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  rw [heq,hrestrict]
  ext i
  simp [y,ne_of_gt hM]

/-- Finite radial cones over the facets form a genuine complete
nonsimplicial rational fan. -/
noncomputable def ReflexiveHV.radialFan (P:ReflexiveHV D) : GeneralFan D where
  cones:=P.normals.image (facet P)
  pointed:=by
    intro s hs
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hs
    exact ⟨castVec u,fun v hv=>by rw [(mem_facet.mp hv).2];norm_num⟩
  complete:=by
    intro x
    obtain ⟨u,hu,hx⟩:=P.facet_cover x
    exact ⟨facet P u,mem_image.mpr ⟨u,hu,rfl⟩,hx⟩
  intersection:=by
    intro s hs t ht x c d hc hd
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hs
    obtain ⟨z,hz,rfl⟩:=mem_image.mp ht
    exact P.cone_intersection hu hz hc hd

theorem ReflexiveHV.exists_smooth_radial_refinement (P:ReflexiveHV D) :
    ∃ G:MatrixFan D,(∀ A∈G.cones,A.det.natAbs=1) ∧ RefinesGeneral G P.radialFan :=
  P.radialFan.exists_smooth_refinement

#print axioms ReflexiveHV.radialFan
#print axioms ReflexiveHV.exists_smooth_radial_refinement
end DouaiBarycentric

