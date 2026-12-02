module
public import ClarkeSource
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
noncomputable section

theorem example_vertices_height (v:Fin 7→ℤ)(hv:v∈exampleVertices):v 6=1 := by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  fin_cases i <;> rfl

theorem example_sigma_preserves_height (z:Fin 7→ℤ):exampleSigma.mulVec z 6=z 6 := by
  rw [exampleSigma_action]
  rfl

theorem example_sigma_involutive : exampleSigma*exampleSigma=1 := by decide

theorem example_sigma_nontrivial : exampleSigma≠1 := by decide

theorem example_vertices_stable (v:Fin 7→ℤ)(hv:v∈exampleVertices):
    exampleSigma.mulVec v∈exampleVertices := by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
  apply Finset.mem_image.mpr
  refine ⟨raySwap i,Finset.mem_univ _,?_⟩
  rw [exampleSigma_action]
  funext j
  exact (raySwap_eq i j).symm

theorem example_rays_span :
    Submodule.span ℝ (Set.range (rays ℝ))=⊤ := by
  apply top_unique
  intro z _
  let S:=Submodule.span ℝ (Set.range (rays ℝ))
  have hS : ∑i:Fin 7,(circuitCoeffs false z i/2) • basisRays ℝ false i∈S := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span (Set.mem_range_self (rayIndex false i))
  have he : (∑i:Fin 7,(circuitCoeffs false z i/2) • basisRays ℝ false i)=z := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have hh:=congrFun (basisSum_coeff false z) j
    change ∑i:Fin 7,circuitCoeffs false z i*basisRays ℝ false i j=2*z j at hh
    calc
      _ = (∑i:Fin 7,circuitCoeffs false z i*basisRays ℝ false i j)/2 := by
        rw [div_eq_mul_inv,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = z j:=by rw [hh];ring
  rw [he] at hS
  exact hS

end
end ClarkeDilates
