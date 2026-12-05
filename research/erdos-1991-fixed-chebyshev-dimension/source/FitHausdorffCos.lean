module
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Set
open scoped ENNReal NNReal

/-- On an interior angular set, passage to the cosine coordinate preserves
the literal metric Hausdorff dimension (the inverse is smooth on its image). -/
theorem dimH_cos_image_eq {T : Set ℝ} (hT : T ⊆ Ioo 0 Real.pi) :
    dimH (Real.cos '' T) = dimH T := by
  apply le_antisymm
  · exact (Real.differentiable_cos.differentiableOn (s := T)).dimH_image_le
  · have hcos : ∀ t ∈ T, Real.cos t ∈ Ioo (-1 : ℝ) 1 := by
      intro t ht
      exact Real.cosPartialHomeomorph.map_source' (hT ht)
    have hdiff : DifferentiableOn ℝ Real.arccos (Real.cos '' T) := by
      rintro _ ⟨t, ht, rfl⟩
      exact (Real.differentiableAt_arccos.mpr
        ⟨(hcos t ht).1.ne', (hcos t ht).2.ne⟩).differentiableWithinAt
    have him : T ⊆ Real.arccos '' (Real.cos '' T) := by
      intro t ht
      exact ⟨Real.cos t, ⟨t, ht, rfl⟩,
        Real.arccos_cos (hT ht).1.le (hT ht).2.le⟩
    exact (dimH_mono him).trans hdiff.dimH_image_le

/-- Nondegenerate affine normalization also preserves dimension. -/
theorem dimH_affine_image_eq (T : Set ℝ) (a L : ℝ) (hL : L ≠ 0) :
    dimH ((fun x : ℝ => a + L*x) '' T) = dimH T := by
  let f : ℝ → ℝ := fun x => a + L*x
  let g : ℝ → ℝ := fun y => (y-a)/L
  have hf : DifferentiableOn ℝ f T := by dsimp [f]; fun_prop
  have hg : DifferentiableOn ℝ g (f '' T) := by dsimp [g]; fun_prop
  have hs : T ⊆ g '' (f '' T) := by
    intro x hx
    refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
    dsimp [f,g]
    field_simp [hL] <;> ring
  exact le_antisymm hf.dimH_image_le ((dimH_mono hs).trans hg.dimH_image_le)

end Erdos1991Cesaro.FixedCheb
