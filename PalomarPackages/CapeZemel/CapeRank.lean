module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi

open scoped BigOperators
@[expose] public section
namespace CapeZemel

noncomputable section

variable {I J W : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [AddCommGroup W] [Module ℚ W]

def relationMap (v : I → W) : (I → ℚ) →ₗ[ℚ] W where
  toFun f := ∑ i, f i • v i
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum, mul_smul]

def restrictCoordinates (S : Finset I) : (I → ℚ) →ₗ[ℚ] (S → ℚ) where
  toFun f i := f i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def projectionRank (v : I → W) (S : Finset I) : ℕ :=
  Module.finrank ℚ ((LinearMap.ker (relationMap v)).map (restrictCoordinates S))

def switchedRelation (σ : I ≃ J) (r : I → ℚˣ) (f : I → ℚ) : J → ℚ :=
  fun j => (r (σ.symm j) : ℚ) * f (σ.symm j)

omit [DecidableEq I] [DecidableEq J] in
theorem switched_mem_kernel (v : I → W) (u : J → W) (σ : I ≃ J) (r : I → ℚˣ)
    (A : W ≃ₗ[ℚ] W) (hA : ∀ i, A (v i) = (r i : ℚ) • u (σ i))
    {f : I → ℚ} (hf : f ∈ LinearMap.ker (relationMap v)) :
    switchedRelation σ r f ∈ LinearMap.ker (relationMap u) := by
  rw [LinearMap.mem_ker] at hf ⊢
  change (∑ j, ((r (σ.symm j) : ℚ) * f (σ.symm j)) • u j) = 0
  rw [← Equiv.sum_comp σ]
  simp only [Equiv.symm_apply_apply, mul_comm (↑(r _) : ℚ)]
  simp_rw [mul_smul, ← hA, ← map_smul]
  rw [← map_sum, ← show relationMap v f = ∑ i, f i • v i from rfl, hf, map_zero]

def pullCoordinates (S : Finset I) (T : Finset J) (σ : I ≃ J) (r : I → ℚˣ)
    (hST : ∀ i ∈ S, σ i ∈ T) : (T → ℚ) →ₗ[ℚ] (S → ℚ) where
  toFun g i := ((r i)⁻¹ : ℚˣ) * g ⟨σ i, hST i i.property⟩
  map_add' f g := by ext i; simp [mul_add]
  map_smul' c f := by ext i; simp [mul_left_comm]

omit [DecidableEq I] [DecidableEq J] in
theorem projectionRank_mono_switch (v : I → W) (u : J → W) (S : Finset I) (T : Finset J)
    (σ : I ≃ J) (r : I → ℚˣ) (A : W ≃ₗ[ℚ] W)
    (hA : ∀ i, A (v i) = (r i : ℚ) • u (σ i))
    (hST : ∀ i ∈ S, σ i ∈ T) :
    projectionRank v S ≤ projectionRank u T := by
  let R := LinearMap.ker (relationMap v)
  let R' := LinearMap.ker (relationMap u)
  let F := pullCoordinates S T σ r hST
  have hsub : R.map (restrictCoordinates S) ≤ (R'.map (restrictCoordinates T)).map F := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
    let g' := switchedRelation σ r g
    have h' : g' ∈ R' := switched_mem_kernel v u σ r A hA hg
    apply Submodule.mem_map.mpr
    refine ⟨restrictCoordinates T g', Submodule.mem_map.mpr ⟨g', h', rfl⟩, ?_⟩
    ext i
    change (↑((r i)⁻¹) : ℚ) * ((↑(r (σ.symm (σ i))) : ℚ) *
      g (σ.symm (σ i))) = g i
    simp
  exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)

end
end CapeZemel
