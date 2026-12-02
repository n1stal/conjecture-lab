module
public import PhysicalRealization
@[expose] public section
open Set Filter MeasureTheory Metric Topology Finset
open scoped Pointwise
namespace EhrhartCluster
variable {I R J:Type*} [Fintype I] [Fintype R] [Fintype J]
def zpair (p:(R→ℤ)×(J→ℤ)):(R→ℝ)×(J→ℝ):=(zcast p.1,zcast p.2)
def latticePolytope (P:Set ((R→ℝ)×(J→ℝ))):Prop:=
  ∃V:Finset ((R→ℤ)×(J→ℤ)), P=convexHull ℝ (zpair '' (V:Set _))
omit [Fintype I] in
theorem mixedHull_grid_raw (b:I→R→ℤ)(C:I→Set (J→ℝ))(q:ℕ):
    mixedHull (fun i=>zcast (b i)) (fun i=>gridHull q (C i))=
      convexHull ℝ (⋃i,({zcast (b i)}:Set (R→ℝ))×ˢ(gridLift q '' (gridFloor q '' C i))):=by
  let V:=fun i=>({zcast (b i)}:Set (R→ℝ))×ˢ(gridLift q '' (gridFloor q '' C i))
  have A(i:I):({zcast (b i)}:Set (R→ℝ))×ˢgridHull q (C i)=convexHull ℝ (V i):=by
    simp [V,gridHull,convexHull_prod]
  unfold mixedHull
  simp only [A]
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    apply iUnion_subset
    intro i
    exact convexHull_mono (subset_iUnion V i)
  · apply convexHull_mono
    apply iUnion_mono
    exact fun i=>subset_convexHull ℝ (V i)
theorem rounded_is_lattice_polytope (b:I→R→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))
    (q:ℕ)(hq:0<q):latticePolytope (roundedPoly b C q):=by
  let V: Set ((R→ℤ)×(J→ℤ)):=⋃i,({b i}:Set (R→ℤ)) ×ˢ (gridFloor q '' C i)
  have f:V.Finite:=Set.finite_iUnion fun i=>(Set.finite_singleton _).prod (integer_floor_image_finite q (C i) (cp i))
  refine ⟨f.toFinset,?_⟩
  rw [Set.Finite.coe_toFinset,roundedPoly,mixedHull_grid_raw,LinearMap.image_convexHull]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨a,x⟩,hh,rfl⟩
    obtain ⟨i,hi⟩:=mem_iUnion.mp hh
    obtain ⟨ha,z,hz,he⟩:=hi
    change a=zcast (b i) at ha
    refine ⟨(b i,z),mem_iUnion.mpr ⟨i,rfl,hz⟩,?_⟩
    apply Prod.ext
    · exact ha.symm
    · change gridLift q z=x at he
      subst x
      funext j
      change (z j:ℝ)=(q:ℝ)*((z j:ℝ)/q)
      field_simp
  · rintro ⟨⟨a,z⟩,hv,rfl⟩
    obtain ⟨i,hi⟩:=mem_iUnion.mp hv
    refine ⟨(zcast a,gridLift q z),mem_iUnion.mpr ⟨i,?_,z,hi.2,rfl⟩,?_⟩
    · change zcast a=zcast (b i)
      exact congrArg zcast hi.1
    · apply Prod.ext
      · rfl
      · funext j
        change (q:ℝ)*((z j:ℝ)/q)=(z j:ℝ)
        field_simp
#print axioms rounded_is_lattice_polytope
end EhrhartCluster
