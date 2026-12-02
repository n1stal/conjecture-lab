module
public import WallChartReal

@[expose] public section


namespace DouaiBarycentric
open DouaiStellar DouaiStar DouaiSharp MeasureTheory Set ENNReal Finset Matrix Classical
variable {k:Nat}

def ridgeCell {u z:L k} (C:RidgeChart u z) (w:Finset (L k)) : Set (Fin k→ℝ) :=
  {y|C.real.symm (1,0,y)∈coneS w}

def wallPyramid {u z:L k} (C:RidgeChart u z) (w:Finset (L k)) : Set (ℝ×(Fin k→ℝ)) :=
  {p|p.1∈Set.Icc (0:ℝ) 1 ∧ C.real.symm (p.1,0,p.2)∈coneS w}

theorem ridgeCell_closed (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    {w:Finset (L k)} (N:WallNeighbors F w) {u z:L k} (C:RidgeChart u z) :
    IsClosed (ridgeCell C w) := by
  have hc:=subCone_closed F hray N.left_present (subset_insert _ _)
  exact hc.preimage (C.real.symm.continuous_of_finiteDimensional.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

theorem wallPyramid_closed (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    {w:Finset (L k)} (N:WallNeighbors F w) {u z:L k} (C:RidgeChart u z) :
    IsClosed (wallPyramid C w) := by
  have hc:=subCone_closed F hray N.left_present (subset_insert _ _)
  exact (isClosed_Icc.preimage continuous_fst).inter (hc.preimage
    (C.real.symm.continuous_of_finiteDimensional.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))))

noncomputable def wallHeights (P:ReflexiveHV (Dim k)) (w:Finset (L k)) (hw:w.card=k+1) :
    Fin (k+1)→ℝ := fun j=>P.heightZ (wallIndex w hw j).val

theorem wallHeights_pos (P:ReflexiveHV (Dim k)) (F:Fan (L k) k) (hray:∀ r,F.ray r=r)
    {w:Finset (L k)} (N:WallNeighbors F w) (hw:w.card=k+1) :
    ∀ j,0<wallHeights P w hw j := by
  intro j
  change 0<(P.heightZ (wallIndex w hw j).val:ℝ)
  exact_mod_cast heightZ_mem_pos P F hray N.left_present (mem_insert_of_mem (wallIndex w hw j).property)

theorem wallPyramid_eq_image (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    (hw:w.card=k+1) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z) :
    wallPyramid C w=(wallChartReal P F hray N hw hu hz hne C) '' WeightedSimplex (wallHeights P w hw) := by
  let E:=wallChartReal P F hray N hw hu hz hne C
  have hE:∀ c:Fin (k+1)→ℝ,E c=ridgeProject ℝ k (C.real (wallLinR w hw c)):=
    wallChartReal_apply P F hray N hw hu hz hne C
  have hzero:=wallChartReal_second_zero P F hray N hw hu hz hne C
  have hfirst:∀ c:Fin (k+1)→ℝ,(E c).1=∑ j,wallHeights P w hw j*c j :=
    wallChartReal_first P F hray N hw hu hz hne C
  have hfull:∀ c:Fin (k+1)→ℝ,C.real (wallLinR w hw c)=((E c).1,0,(E c).2) := by
    intro c
    rw [hE c]
    exact Prod.ext rfl (Prod.ext (hzero c) rfl)
  ext p
  constructor
  · intro hp
    obtain ⟨d,hd⟩:=hp.2
    let c:Fin (k+1)→ℝ:=fun j=>d (wallIndex w hw j).val
    have hc:∀ j,0≤c j:=fun j=>hd.1 _ (wallIndex w hw j).property
    have hrep:wallLinR w hw c=C.real.symm (p.1,0,p.2):=
      (wallLinR_rep w hw d).trans hd.2
    have he:E c=p := by
      rw [hE,hrep,C.real.apply_symm_apply]
      rfl
    refine ⟨c,⟨hc,?_⟩,he⟩
    have h:=hfirst c
    rw [he] at h
    rw [←h]
    exact hp.1.2
  · rintro ⟨c,hc,rfl⟩
    constructor
    · rw [hfirst c]
      exact ⟨sum_nonneg (fun j _=>mul_nonneg (wallHeights_pos P F hray N hw j).le (hc.1 j)),hc.2⟩
    · rw [←hfull c,C.real.symm_apply_apply]
      exact wallLinR_inCone w hw c hc.1

theorem wallPyramid_volume (P:ReflexiveHV (Dim k)) (F:Fan (L k) k)
    (hray:∀ r,F.ray r=r) {w:Finset (L k)} (N:WallNeighbors F w)
    (hw:w.card=k+1) {u z:L k}
    (hu:NormalProfile P (insert N.left w) u)
    (hz:NormalProfile P (insert N.right w) z) (hne:u≠z) (C:RidgeChart u z) :
    volume (wallPyramid C w)=ENNReal.ofReal ((∏ j,(wallHeights P w hw j)⁻¹)/(k+1).factorial) := by
  let E:=wallChartReal P F hray N hw hu hz hne C
  have hE:wallPyramid C w=E '' WeightedSimplex (wallHeights P w hw):=
    wallPyramid_eq_image P F hray N hw hu hz hne C
  have hp:E⁻¹' wallPyramid C w=WeightedSimplex (wallHeights P w hw) := by
    rw [hE,Set.preimage_image_eq _ E.injective]
  have hh:volume (E⁻¹' wallPyramid C w)=volume (wallPyramid C w):=
    (wallChartReal_preserving P F hray N hw hu hz hne C).measure_preimage
      (wallPyramid_closed F hray N C).measurableSet.nullMeasurableSet
  rw [hp,weightedSimplex_volume _ (wallHeights_pos P F hray N hw)] at hh
  exact hh.symm

#print axioms wallPyramid_eq_image
#print axioms wallPyramid_volume
end DouaiBarycentric


