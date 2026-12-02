module
public import StellarStep

@[expose] public section
namespace DouaiStellar
open Matrix Finset
variable {D : Type*} [Fintype D] [DecidableEq D]

def maxIndex (F:MatrixFan D) : Nat := F.cones.sup (fun A=>A.det.natAbs)

def maxCount (F:MatrixFan D) : Nat := (F.cones.filter (fun A=>A.det.natAbs=maxIndex F)).card

theorem index_le_max (F:MatrixFan D) {A:ZMat D} (hA:A∈F.cones) :
    A.det.natAbs≤maxIndex F := Finset.le_sup (f:=fun B=>B.det.natAbs) hA

theorem exists_max_index (F:MatrixFan D) :
    ∃ A∈F.cones,A.det.natAbs=maxIndex F := by
  have hne : F.cones.Nonempty := by
    obtain ⟨A,hA,_,_,_⟩ := F.complete (0:RVec D)
    exact ⟨A,hA⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image F.cones (fun B=>B.det.natAbs) hne
  exact ⟨A,hA,le_antisymm (index_le_max F hA) (Finset.sup_le hmax)⟩

/-- The lexicographic progress measure (largest index, number of cones
attaining that index) strictly decreases when an index-maximal
nonunimodular cone is subdivided. -/
theorem stellar_measure (F:MatrixFan D) (A:ZMat D) (hA:A∈F.cones)
    (hmax:A.det.natAbs=maxIndex F)
    (w:ZVec D) (α:RVec D) (hα:∀ j,0≤α j ∧ α j<1)
    (hpos:∃ j,0<α j) (hrep:castMat A *ᵥ α=castVec w) :
    let G:=stellarStep F A hA w α hα hpos hrep
    maxIndex G<maxIndex F ∨ (maxIndex G=maxIndex F ∧ maxCount G<maxCount F) := by
  classical
  let G := stellarStep F A hA w α hα hpos hrep
  have hle : maxIndex G≤maxIndex F := by
    apply Finset.sup_le
    intro M hM
    obtain ⟨B,hB,hm⟩ := (refined_mem F A α w M).mp hM
    exact le_trans (hm.det_bound (F.nonsingular A hA) (F.nonsingular B hB) hα hrep).2.1
      (index_le_max F hB)
  rcases eq_or_lt_of_le hle with he|hlt
  · right
    refine ⟨he,?_⟩
    have hsub : G.cones.filter (fun M=>M.det.natAbs=maxIndex G)⊆
        (F.cones.filter (fun B=>B.det.natAbs=maxIndex F)).erase A := by
      intro M hM
      have hmdata := mem_filter.mp hM
      obtain ⟨B,hB,hm⟩ := (refined_mem F A α w M).mp hmdata.1
      have hdet := hm.det_bound (F.nonsingular A hA) (F.nonsingular B hB) hα hrep
      have hMmax : M.det.natAbs=maxIndex F := hmdata.2.trans he
      have hBmax : B.det.natAbs=maxIndex F := by
        have hbound := index_le_max F hB
        omega
      have heq := hdet.2.2 (hMmax.trans hBmax.symm)
      have hMB : M=B := heq.1
      have hne : B≠A := by
        intro hba
        have hcarrier : carrier A α⊆rays B := by rw [hba];exact filter_subset _ _
        exact heq.2 hcarrier
      rw [hMB]
      exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨hB,hBmax⟩⟩
    have hcard := card_le_card hsub
    have hf:A∈F.cones.filter (fun B=>B.det.natAbs=maxIndex F) := mem_filter.mpr ⟨hA,hmax⟩
    rw [card_erase_of_mem hf] at hcard
    have hpos' := card_pos.mpr ⟨A,hf⟩
    change maxCount G<maxCount F
    unfold maxCount
    omega
  · exact Or.inl hlt

/-- Every finite complete simplicial lattice fan admits a finite
complete unimodular refinement by repeated determinant-decreasing
stellar subdivisions. This is a constructive mathematical existence
proof; no termination assumption is needed. -/
theorem exists_smooth_refinement (F:MatrixFan D) :
    ∃ G:MatrixFan D,(∀ M∈G.cones,M.det.natAbs=1) ∧ Refines G F := by
  by_cases hs:∀ M∈F.cones,M.det.natAbs=1
  · exact ⟨F,hs,Refines.refl F⟩
  · obtain ⟨A,hA,hmax⟩ := exists_max_index F
    have hdet := F.nonsingular A hA
    have hindex : 1<A.det.natAbs := by
      by_contra! hbad
      apply hs
      intro M hM
      have hle := index_le_max F hM
      have hp := Int.natAbs_pos.mpr (F.nonsingular M hM)
      omega
    obtain ⟨w,α,hα,hpos,hrep,hw⟩ := lattice_point_in_box A hdet hindex
    let G := stellarStep F A hA w α hα hpos hrep
    obtain ⟨H,hH,hHG⟩ := exists_smooth_refinement G
    exact ⟨H,hH,hHG.trans (stellar_refines F A hA w α hα hpos hrep)⟩
termination_by (maxIndex F,maxCount F)
decreasing_by
  have hh := stellar_measure F A hA hmax w α hα hpos hrep
  change maxIndex G<maxIndex F ∨ (maxIndex G=maxIndex F ∧ maxCount G<maxCount F) at hh
  rcases hh with hh|⟨heq,hh⟩
  · exact Prod.Lex.left _ _ hh
  · rw [heq]
    exact Prod.Lex.right _ hh

#print axioms stellar_measure
#print axioms exists_smooth_refinement
end DouaiStellar


