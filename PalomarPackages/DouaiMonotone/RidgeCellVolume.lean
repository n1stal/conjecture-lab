module
public import CellBase

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
open scoped Pointwise
variable {k:Nat}

theorem wallSection_scale (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w) (hw:w.card=k+1)
    {u z:L k} (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z)
    (s:ℝ) (hs:s∈Set.Icc (0:ℝ) 1) :
    Prod.mk s ⁻¹' wallPyramid C w=s • ridgeCell C w := by
  ext y
  constructor
  · intro hy
    have hcone:C.real.symm (s,0,y)∈coneS w:=hy.2
    by_cases h:s=0
    · have hx:C.real.symm (s,0,y)=0 := by
        apply cone_height_zero P F hray N hu hcone
        rw [←C.first_real,C.real.apply_symm_apply]
        exact h
      have hy0:y=0 := by
        have hh:=congrArg C.real hx
        rw [C.real.apply_symm_apply,map_zero] at hh
        exact congrArg (fun p:ℝ×(ℝ×(Fin k→ℝ))=>p.2.2) hh
      obtain ⟨p,hp⟩:=ridgeCell_nonempty P F hray N hw hu hz hne C
      exact ⟨p,hp,by simp [h,hy0]⟩
    · have hpos:0<s:=lt_of_le_of_ne hs.1 (Ne.symm h)
      let y0:Fin k→ℝ:=s⁻¹ • y
      have hrel:C.real.symm (1,0,y0)=s⁻¹ • C.real.symm (s,0,y) := by
        rw [←map_smul]
        congr 1
        apply Prod.ext
        · change (1:ℝ)=s⁻¹*s
          exact (inv_mul_cancel₀ h).symm
        · apply Prod.ext
          · simp
          · rfl
      have hmem:y0∈ridgeCell C w := by
        change C.real.symm (1,0,y0)∈coneS w
        rw [hrel]
        exact cone_smul_pos hcone (inv_nonneg.mpr hs.1)
      exact ⟨y0,hmem,by simp [y0,smul_smul,mul_inv_cancel₀ h]⟩
  · rintro ⟨y0,hy0,rfl⟩
    refine ⟨hs,?_⟩
    change C.real.symm (s,0,s • y0)∈coneS w
    have hrel:C.real.symm (s,0,s • y0)=s • C.real.symm (1,0,y0) := by
      rw [←map_smul]
      congr 1
      apply Prod.ext
      · simp
      · apply Prod.ext
        · simp
        · rfl
    rw [hrel]
    exact cone_smul_pos hy0 hs.1

theorem wallPyramid_volume_section (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w) (hw:w.card=k+1)
    {u z:L k} (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z) :
    volume (wallPyramid C w)=ENNReal.ofReal ((1:ℝ)/(k+1))*volume (ridgeCell C w) := by
  have hT:MeasurableSet (wallPyramid C w):=(wallPyramid_closed F hray N C).measurableSet
  rw [Measure.volume_eq_prod ℝ (Fin k→ℝ),Measure.prod_apply hT]
  have hs:∀ s:ℝ,volume (Prod.mk s ⁻¹' wallPyramid C w)
      =(Set.Icc (0:ℝ) 1).indicator (fun t=>ENNReal.ofReal (t^k)*volume (ridgeCell C w)) s := by
    intro s
    by_cases h:s∈Set.Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem h,wallSection_scale P F hray N hw hu hz hne C s h,
        Measure.addHaar_smul_of_nonneg volume h.1,Module.finrank_pi,Fintype.card_fin]
    · rw [Set.indicator_of_notMem h]
      have he:Prod.mk s ⁻¹' wallPyramid C w=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact h hy.1
      rw [he,measure_empty]
  simp_rw [hs]
  rw [lintegral_indicator measurableSet_Icc,
    lintegral_mul_const' _ _ (ridgeCell_finite P F hray N hw hu hz hne C),lintegral_unit_pow]

/-- Actual normalized ridge-cell Lebesgue volume in the saturated
tangent chart equals the exact reciprocal product of integer ray
heights. This proves the geometric volume factor, not an assumption. -/
theorem ridgeCell_normalized_volume (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w) (hw:w.card=k+1)
    {u z:L k} (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z) :
    (k.factorial:ℝ)*(volume (ridgeCell C w)).toReal=
      ∏ r∈w,(P.heightZ r:ℝ)⁻¹ := by
  have he:ENNReal.ofReal ((∏ j,(wallHeights P w hw j)⁻¹)/(k+1).factorial)
      =ENNReal.ofReal ((1:ℝ)/(k+1))*volume (ridgeCell C w) := by
    rw [←wallPyramid_volume P F hray N hw hu hz hne C,wallPyramid_volume_section P F hray N hw hu hz hne C]
  have hn:0≤(∏ j,(wallHeights P w hw j)⁻¹)/(k+1).factorial := by
    apply div_nonneg
    · exact prod_nonneg (fun j _=>inv_nonneg.mpr (wallHeights_pos P F hray N hw j).le)
    · positivity
  have hreal:=congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal hn,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤1/(k+1))] at hreal
  have hprod:(∏ j,(wallHeights P w hw j)⁻¹)=∏ r∈w,(P.heightZ r:ℝ)⁻¹ := by
    rw [←prod_attach w (fun r=>(P.heightZ r:ℝ)⁻¹)]
    exact (wallIndex w hw).prod_comp (fun r=>(P.heightZ r.val:ℝ)⁻¹)
  rw [hprod,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hreal
  have hp:0<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
  have hk:0<(k+1:ℝ):=by positivity
  field_simp at hreal
  simpa [one_div] using hreal.symm

#print axioms wallSection_scale
#print axioms ridgeCell_normalized_volume
end DouaiBarycentric


