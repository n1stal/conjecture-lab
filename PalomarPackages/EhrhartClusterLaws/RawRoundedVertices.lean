module
public import BaseBox
@[expose] public section
open Set Finset MeasureTheory EhrhartCluster
open scoped Pointwise
namespace BraunQuestion
variable {I R J:Type*} [Fintype I] [Fintype R] [Fintype J]
noncomputable def rawRoundedSet (b:I→R→ℤ)(C:I→Set (J→ℝ))(q:ℕ):Set ((R→ℤ)×(J→ℤ)):=
  ⋃i,({b i}:Set (R→ℤ)) ×ˢ (gridFloor q '' C i)
omit [Fintype R] in
theorem rawRounded_finite (b:I→R→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))(q:ℕ):
    (rawRoundedSet b C q).Finite :=
  Set.finite_iUnion fun i=>(Set.finite_singleton _).prod (integer_floor_image_finite q (C i) (cp i))
noncomputable def rawRoundedVertices (b:I→R→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))(q:ℕ):Finset ((R→ℤ)×(J→ℤ)):=
  (rawRounded_finite b C cp q).toFinset
theorem rawRounded_poly (b:I→R→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))(q:ℕ)(hq:0<q):
    roundedPoly b C q=convexHull ℝ (zpair '' (rawRoundedVertices b C cp q:Set _)) := by
  rw [rawRoundedVertices,Set.Finite.coe_toFinset,roundedPoly,mixedHull_grid_raw,LinearMap.image_convexHull]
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
omit [Fintype R] in
theorem rawRounded_bounds (b:I→R→ℤ)(C:I→Set (J→ℝ))(cp:∀i,IsCompact (C i))(q:ℕ)
    (A B:ℤ)(hb:∀i j, -A≤b i j ∧ b i j≤A)
    (hc:∀i,∀x∈C i,∀j,(-B:ℝ)≤x j ∧ x j≤(B:ℝ))
    (v:↥(rawRoundedVertices b C cp q)):
    (∀j, -A≤v.val.1 j ∧ v.val.1 j≤A) ∧ ∀j, -(q:ℤ)*B≤v.val.2 j ∧ v.val.2 j≤(q:ℤ)*B :=by
  have H:v.val∈rawRoundedSet b C q:=(Set.Finite.mem_toFinset _).mp v.property
  obtain ⟨i,hi⟩:=mem_iUnion.mp H
  obtain ⟨hf,t,ht,he⟩:=hi
  change v.val.1=b i at hf
  refine ⟨by rw [hf];exact hb i,?_⟩
  intro j
  rw [←he]
  change -(q:ℤ)*B≤⌊(q:ℝ)*t j⌋ ∧ ⌊(q:ℝ)*t j⌋≤(q:ℤ)*B
  refine ⟨Int.le_floor.mpr ?_,?_⟩
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left (hc i t ht j).1 (Nat.cast_nonneg q : (0:ℝ)≤q)]
  · have H' : (q:ℝ)*t j≤(q:ℝ)*(B:ℝ) := mul_le_mul_of_nonneg_left (hc i t ht j).2 (by positivity)
    have Z: (q:ℝ)*(B:ℝ)=((q:ℤ)*B:ℤ) := by push_cast;rfl
    rw [Z] at H'
    exact_mod_cast (Int.floor_le ((q:ℝ)*t j)).trans H'
end BraunQuestion
