module
public import TorusHaar
public import Mathlib.MeasureTheory.Group.Integral
@[expose] public section
open Finset Filter Set UnitAddTorus Complex MeasureTheory
open scoped Topology
namespace EhrhartCluster
variable {ι J:Type*} [Fintype ι] [AddCommGroup J] [TopologicalSpace J] [IsTopologicalAddGroup J]
    [CompactSpace J] [MeasurableSpace J] [BorelSpace J]
noncomputable def imageIntegral (φ:J→+UnitAddTorus ι)(hφ:Continuous φ)(μ:Measure J)
    [IsProbabilityMeasure μ]:C(UnitAddTorus ι, ℂ) →ₗ[ℂ] ℂ where
  toFun f:=∫x,f (φ x) ∂μ
  map_add' f g:=integral_add ((f.continuous.comp hφ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                   ((g.continuous.comp hφ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c f:=by change (∫ x, c • f (φ x) ∂μ)=c • ∫ x, f (φ x) ∂μ;exact integral_smul c _
omit [Fintype ι] [IsTopologicalAddGroup J] in
theorem imageIntegral_bound (φ:J→+UnitAddTorus ι)(hφ:Continuous φ)(μ:Measure J)
    [IsProbabilityMeasure μ](f:C(UnitAddTorus ι, ℂ)):‖imageIntegral φ hφ μ f‖≤‖f‖:=by
  change ‖∫x,f (φ x) ∂μ‖≤‖f‖
  calc
    _≤∫x,‖f (φ x)‖ ∂μ:=norm_integral_le_integral_norm _
    _≤∫_:J,‖f‖ ∂μ:=by
      apply integral_mono _ (integrable_const _) (fun x=>ContinuousMap.norm_coe_le_norm f _)
      exact ((f.continuous.comp hφ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm
    _=‖f‖:=by simp
theorem image_monomial_zero (φ:J→+UnitAddTorus ι)(hφ:Continuous φ)(μ:Measure J)
    [IsProbabilityMeasure μ][μ.IsAddRightInvariant](w:ι→ℤ)(z:J)(hz:mFourier w (φ z)≠1):
    imageIntegral φ hφ μ (mFourier w)=0:=by
  let S:=∫x,mFourier w (φ x) ∂μ
  have E:S*mFourier w (φ z)=S:=by
    dsimp only [S]
    rw [←integral_mul_const]
    simp_rw [←mono_at_add,←map_add]
    exact integral_add_right_eq_self (fun x=>mFourier w (φ x)) z
  exact (mul_eq_zero.mp (show S*(mFourier w (φ z)-1)=0 by rw [mul_sub,E,mul_one,sub_self])).resolve_right (fun e=>hz (sub_eq_zero.mp e))
/-- Normalized counting measures on changing finite subgroups weakly converge
to the Haar law on a compact subgroup exactly as predicted by stabilized characters. -/
theorem finite_groups_to_image_haar (G:ℕ→AddSubgroup (UnitAddTorus ι)) [∀n,Fintype (G n)]
    (φ:J→+UnitAddTorus ι)(hφ:Continuous φ)(μ:Measure J)
    [IsProbabilityMeasure μ][μ.IsAddRightInvariant]
    (stable:∀w:ι→ℤ,∀ᶠ n in atTop,(∀g:G n,mFourier w g.val=1) ↔ ∀z:J,mFourier w (φ z)=1)
    (f:C(UnitAddTorus ι, ℂ)):
    Tendsto (fun n=>torusAverage (G n) 0 f) atTop (𝓝 (imageIntegral φ hφ μ f)):=by
  classical
  apply fourier_eventual_test _ _ (fun n=>torusAverage_bound (G n) 0) (imageIntegral_bound φ hφ μ) _ f
  intro w
  filter_upwards [stable w] with n he
  by_cases h:∀z:J,mFourier w (φ z)=1
  · have g:=he.mpr h
    change (∑a:G n,mFourier w (0+a.val))/(Fintype.card (G n):ℂ)=∫x,mFourier w (φ x) ∂μ
    simp [g,h,Fintype.card_ne_zero]
  · have hn:¬∀g:G n,mFourier w g.val=1:=fun e=>h (he.mp e)
    push Not at h hn
    obtain ⟨z,hz⟩:=h
    rw [image_monomial_zero φ hφ μ w z hz]
    change (∑a:G n,mFourier w (0+a.val))/(Fintype.card (G n):ℂ)=0
    rw [coset_character_zero (G n) 0 w hn,zero_div]
#print axioms finite_groups_to_image_haar
end EhrhartCluster
