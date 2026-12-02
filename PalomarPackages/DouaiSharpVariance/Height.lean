module
public import ReflexiveFan

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix
variable {D:Type*} [Fintype D] [DecidableEq D]

def dotI (u x:LV D) : ℤ := ∑ i,u i*x i

omit [DecidableEq D] in
theorem cast_dotI (u x:LV D) :
    (dotI u x:ℝ)=scalar (castVec u) (castVec x) := by
  simp [dotI,scalar,castVec]

noncomputable def ReflexiveHV.heightZ (P:ReflexiveHV D) (x:LV D) : ℤ :=
  (P.normals.image (fun u=>dotI u x)).max' (P.normals_nonempty.image _)

theorem ReflexiveHV.heightZ_le (P:ReflexiveHV D) (x:LV D) {k:ℤ} :
    P.heightZ x≤k ↔ ∀ u∈P.normals,dotI u x≤k := by
  classical
  unfold heightZ
  rw [Finset.max'_le_iff]
  constructor
  · intro h u hu
    exact h _ (mem_image.mpr ⟨u,hu,rfl⟩)
  · intro h z hz
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hz
    exact h u hu

theorem ReflexiveHV.dot_le_height (P:ReflexiveHV D) (x:LV D) {u:LV D}
    (hu:u∈P.normals) : dotI u x≤P.heightZ x :=
  (P.heightZ_le x).mp le_rfl u hu

theorem ReflexiveHV.heightZ_zero (P:ReflexiveHV D) : P.heightZ 0=0 := by
  classical
  apply le_antisymm
  · exact (P.heightZ_le 0).mpr (by intro u hu;simp [dotI])
  · obtain ⟨u,hu⟩:=P.normals_nonempty
    simpa [dotI] using P.dot_le_height 0 hu

theorem ReflexiveHV.heightZ_pos (P:ReflexiveHV D) {x:LV D} (hx:x≠0) :
    0<P.heightZ x := by
  have hcast:castVec x≠0 := by
    intro h
    apply hx
    ext i
    have he:=congrFun h i
    change (x i:ℝ)=0 at he
    change x i=0
    exact_mod_cast he
  obtain ⟨u,hu,hp⟩:=P.positive_normal hcast
  rw [←cast_dotI] at hp
  exact lt_of_lt_of_le (by exact_mod_cast hp) (P.dot_le_height x hu)

theorem ReflexiveHV.heightZ_nonneg (P:ReflexiveHV D) (x:LV D) : 0≤P.heightZ x := by
  by_cases hx:x=0
  · simpa [hx] using le_of_eq P.heightZ_zero.symm
  · exact (P.heightZ_pos hx).le

noncomputable def ReflexiveHV.height (P:ReflexiveHV D) (x:LV D) : ℕ :=
  (P.heightZ x).toNat

theorem ReflexiveHV.int_height (P:ReflexiveHV D) (x:LV D) :
    (P.height x:ℤ)=P.heightZ x := Int.toNat_of_nonneg (P.heightZ_nonneg x)

/-- For lattice points, k-dilate of the reflexive polytope is precisely
height at most k in its finite integral H-description. -/
theorem ReflexiveHV.height_le_iff (P:ReflexiveHV D) (x:LV D) (k:ℕ) :
    P.height x≤k ↔ ∀ u∈P.normals,dotI u x≤(k:ℤ) := by
  rw [←P.heightZ_le,←P.int_height]
  exact_mod_cast (Iff.rfl : P.height x≤k ↔ P.height x≤k)

theorem ReflexiveHV.heightZ_eq_normal (P:ReflexiveHV D) {u:LV D}
    (hu:u∈P.normals) {x:LV D} (hx:InCone (facet P u) (castVec x)) :
    P.heightZ x=dotI u x := by
  obtain ⟨c,hc⟩:=hx
  apply le_antisymm
  · apply (P.heightZ_le x).mpr
    intro z hz
    have he:=P.other_scalar_le hz hc
    rw [←cast_dotI,←cast_dotI] at he
    exact_mod_cast he
  · exact P.dot_le_height x hu

theorem ReflexiveHV.refined_cone_normal (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) {A:ZMat D} (hA:A∈G.cones) :
    ∃ u∈P.normals,∀ c:RV D,(∀ j,0≤c j)→InCone (facet P u) (castMat A *ᵥ c) := by
  obtain ⟨s,hs,h⟩:=hG A hA
  change s∈P.normals.image (facet P) at hs
  obtain ⟨u,hu,rfl⟩:=mem_image.mp hs
  exact ⟨u,hu,h⟩

theorem ReflexiveHV.height_linear_matrix (P:ReflexiveHV D) (G:MatrixFan D)
    (hG:RefinesGeneral G P.radialFan) {A:ZMat D} (hA:A∈G.cones)
    (c:D→ℕ) : P.height (A *ᵥ fun j=>(c j:ℤ))=∑ j,c j*P.height (column A j) := by
  classical
  obtain ⟨u,hu,h⟩:=P.refined_cone_normal G hG hA
  have hray:∀ j:D,P.heightZ (column A j)=dotI u (column A j) := by
    intro j
    apply P.heightZ_eq_normal hu
    rw [←basis_rep A j]
    exact h _ (by intro i;split<;>norm_num)
  have hcombo:P.heightZ (A *ᵥ fun j=>(c j:ℤ))=dotI u (A *ᵥ fun j=>(c j:ℤ)) := by
    apply P.heightZ_eq_normal hu
    rw [cast_mulVec]
    exact h _ (fun _=>Int.cast_nonneg (Int.natCast_nonneg _))
  apply Int.ofNat_inj.mp
  push_cast
  rw [P.int_height,hcombo]
  simp_rw [P.int_height,hray]
  unfold dotI Matrix.mulVec dotProduct column
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

#print axioms ReflexiveHV.height_le_iff
#print axioms ReflexiveHV.height_linear_matrix
end DouaiBarycentric


