module

public import FanJetBridge

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial
open scoped BigOperators
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- The cleared identity in the rational coefficient ring, indexed by actual ray
vectors rather than the subtype of all rays. -/
theorem ehrhart_rational_formula (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈G.cones,A.det.natAbs=1) (b:LV D→ℕ)
    (hb:∀ i∈allRays G,b i=P.height i) :
    (∏ i∈allRays G,(1-(X:ℚ[X])^(b i)))*H.map (Int.castRingHom ℚ) =
      (1-X)^(Fintype.card D)*
        (∑ f∈smoothFaces G,∏ i∈allRays G,if i∈f then X^(b i) else 1-X^(b i)) := by
  classical
  let φ:=Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hX:φ X=X := Polynomial.map_X _
  have he:=congrArg φ (ehrhartNumerator_fan_formula P hH G hG hu)
  have hden:(φ (fanDen P G))=(∏ i∈allRays G,(1-(X:ℚ[X])^(b i))) := by
    rw [fanDen,map_prod]
    have hr : ∀ r:↥(allRays G),φ (rayDen P G r) = (1-(X:ℚ[X])^(b r.val)) := by
      intro r
      unfold rayDen
      rw [map_sub,map_pow,map_one]
      rw [hb _ r.property,hX]
    simp_rw [hr]
    rw [Finset.univ_eq_attach]
    exact prod_attach (allRays G) (fun i=>(1-(X:ℚ[X])^(b i)))
  have hnum:(φ (fanNum P G))=(∑ f∈smoothFaces G,∏ i∈allRays G,
      if i∈f then (X:ℚ[X])^(b i) else 1-X^(b i)) := by
    rw [fanNum,map_sum]
    apply sum_congr rfl
    intro f hf
    rw [map_prod]
    have hr : ∀ r:↥(allRays G),φ (rayNum P G f r) =
        if r.val∈f then (X:ℚ[X])^(b r.val) else 1-X^(b r.val) := by
      intro r
      unfold rayNum rayDen
      by_cases h:r.val∈f
      · rw [ite_eq_left h,ite_eq_left h,map_pow,hb _ r.property,hX]
      · rw [ite_eq_right h,ite_eq_right h,map_sub,map_pow,map_one,hb _ r.property,hX]
    simp_rw [hr]
    rw [Finset.univ_eq_attach]
    exact prod_attach (allRays G) (fun i=>if i∈f then (X:ℚ[X])^(b i) else 1-X^(b i))
  simp only [map_mul,map_pow,map_sub,map_one] at he
  rw [hden,hnum,hX] at he
  exact he

/-- Actual Ehrhart numerator coefficients at 1 are equal to the full
face-stratified quadratic jet sum, derived from lattice-point counts. -/
theorem ehrhartNumerator_allFaceJet (P:ReflexiveHV D) {H:ℤ[X]}
    (hH:IsEhrhartNumerator P H) (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈G.cones,A.det.natAbs=1) (b:LV D→ℕ)
    (hb:∀ i∈allRays G,b i=P.height i) :
    Douai.JetEq ((H.map (Int.castRingHom ℚ)).comp (1-X))
      (Douai.allFaceJet (smoothFaces G) (Fintype.card D) b) := by
  classical
  apply Douai.cleared_formula_jet (allRays G) (smoothFaces G) (Fintype.card D) b
  · intro i hi
    rw [hb i hi]
    exact Nat.ne_of_gt (P.ray_height_pos G ⟨i,hi⟩)
  · intro f hf
    refine ⟨mem_smoothFaces_sub G hf,?_⟩
    obtain ⟨A,hA,hs⟩ := (mem_smoothFaces G f).mp hf
    exact (card_le_card hs).trans (by unfold rays; exact card_image_le.trans (by simp))
  · exact ehrhart_rational_formula P hH G hG hu b hb

#print axioms ehrhartNumerator_allFaceJet
end DouaiBarycentric

