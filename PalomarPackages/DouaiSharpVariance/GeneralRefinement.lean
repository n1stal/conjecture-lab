module
public import BaryMatrix

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Matrix
variable {D:Type*} [Fintype D] [DecidableEq D]

/-- Genuine refinement of the original nonsimplicial fan: every new
closed cone is contained in one of the old closed cones. -/
def RefinesGeneral (G:MatrixFan D) (F:GeneralFan D) : Prop :=
  ∀ A∈G.cones,∃ s∈F.cones,∀ c:RV D,(∀ j,0≤c j)→InCone s (castMat A *ᵥ c)

theorem GeneralFan.barycentric_refines (F:GeneralFan D) :
    RefinesGeneral F.barycentric F := by
  classical
  intro A hA
  change A∈F.baryMatrices at hA
  obtain ⟨T,_,rfl⟩ := mem_image.mp hA
  have hT := (mem_filter.mp T.property).1
  have ht := (mem_filter.mp T.property).2
  obtain ⟨s,hs,hchain⟩ := F.mem_chains.mp hT
  refine ⟨s,hs,?_⟩
  intro c hc
  let e:Finset (LV D)→ℝ := fun f=>if h:f∈T.val then c ((fullEquiv T.val ht).symm ⟨f,h⟩) else 0
  have hnon:∀ f∈T.val,0≤e f := by intro f hf; simp [e,hf,hc]
  have hrep:castMat (fullMatrix F T) *ᵥ c=flagValue (chainFlag T.val e) := by
    rw [chainFlag_value,←chainMap_eq]
    change castMat (chainMatrix T.val ht) *ᵥ c=_
    rw [chainMatrix_rep]
    congr 1
    funext f
    simp [e,f.property]
  rw [hrep,←positiveFlag_value (chainFlag T.val e) (fun p hp=>(chainFlag_face hchain e hnon p hp).2.2)]
  exact (positiveFlag_valid (chainFlag T.val e)
    (fun p hp=>⟨(chainFlag_face hchain e hnon p hp).1,(chainFlag_face hchain e hnon p hp).2.1⟩)
    (chainFlag_nested hchain e)).inCone

theorem RefinesGeneral.trans {G H:MatrixFan D} {F:GeneralFan D}
    (h:DouaiStellar.Refines G H) (g:RefinesGeneral H F) : RefinesGeneral G F := by
  intro A hA
  obtain ⟨B,hB,hAB⟩ := h A hA
  obtain ⟨s,hs,hsB⟩ := g B hB
  refine ⟨s,hs,?_⟩
  intro c hc
  obtain ⟨d,hd,he⟩ := hAB c hc
  rw [←he]
  exact hsB d hd

/-- Every finite complete pointed rational fan in arbitrary dimension
has a genuine complete unimodular refinement, containing each new
cone in one original cone. -/
theorem GeneralFan.exists_smooth_refinement (F:GeneralFan D) :
    ∃ G:MatrixFan D,(∀ A∈G.cones,A.det.natAbs=1) ∧ RefinesGeneral G F := by
  obtain ⟨G,hG,hr⟩ := DouaiStellar.exists_smooth_refinement F.barycentric
  exact ⟨G,hG,RefinesGeneral.trans hr F.barycentric_refines⟩

/-- In dimensions at least two the output is also available in the exact
smooth ray-set fan interface used by the quotient-star theorem. -/
theorem GeneralFan.exists_smooth_star_fan {k:ℕ} (F:GeneralFan (Dim k)) :
    ∃ G:MatrixFan (Dim k),∃ hs:∀ A∈G.cones,A.det.natAbs=1,
      RefinesGeneral G F ∧ (smoothMatrixFanToFan G hs).maxCones=coneSets G := by
  obtain ⟨G,hG,hr⟩ := F.exists_smooth_refinement
  exact ⟨G,hG,hr,rfl⟩

#print axioms GeneralFan.barycentric_refines
#print axioms GeneralFan.exists_smooth_refinement
#print axioms GeneralFan.exists_smooth_star_fan
end DouaiBarycentric


