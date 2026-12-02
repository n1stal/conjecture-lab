module
public import TorusTests
public import Mathlib.MeasureTheory.Integral.Pi
@[expose] public section
open Finset Filter Set UnitAddTorus Complex MeasureTheory
open scoped Topology
namespace EhrhartCluster
variable {ι:Type*} [Fintype ι]
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
noncomputable def torusIntegral:C(UnitAddTorus ι, ℂ) →ₗ[ℂ] ℂ where
  toFun f:=∫x, f x
  map_add' f g:=integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                   (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c f:=by change (∫ x, c • f x)=c • ∫ x, f x;exact integral_smul c _
noncomputable def torusAverage (G:AddSubgroup (UnitAddTorus ι)) [Fintype G](o:UnitAddTorus ι):
    C(UnitAddTorus ι, ℂ) →ₗ[ℂ] ℂ where
  toFun f:=(∑g:G,f (o+g.val))/(Fintype.card G:ℂ)
  map_add' f g:=by simp [sum_add_distrib,add_div]
  map_smul' c f:=by simp [←mul_sum,mul_div_assoc]
theorem torusIntegral_bound (f:C(UnitAddTorus ι, ℂ)):‖torusIntegral f‖≤‖f‖:=by
  change ‖∫x,f x‖≤‖f‖
  calc
    _≤∫x,‖f x‖:=norm_integral_le_integral_norm _
    _≤∫_:UnitAddTorus ι,‖f‖:=by
      apply integral_mono _ (integrable_const _) (fun x=>ContinuousMap.norm_coe_le_norm f x)
      exact (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm
    _=‖f‖:=by simp
theorem torusAverage_bound (G:AddSubgroup (UnitAddTorus ι)) [Fintype G](o:UnitAddTorus ι)
    (f:C(UnitAddTorus ι, ℂ)):‖torusAverage G o f‖≤‖f‖:=by
  change ‖(∑g:G,f (o+g.val))/(Fintype.card G:ℂ)‖≤‖f‖
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α:=G))]
  calc
    _≤∑g:G,‖f (o+g.val)‖:=norm_sum_le _ _
    _≤∑_:G,‖f‖:=sum_le_sum (fun g _=>ContinuousMap.norm_coe_le_norm f _)
    _=‖f‖*(Fintype.card G:ℝ):=by simp [mul_comm]
theorem haar_monomial (w:ι→ℤ):
    torusIntegral (mFourier w)=(if w=0 then 1 else 0):=by
  classical
  change (∫x,(mFourier w) x)=_
  have h:=(orthonormal_iff_ite.mp (orthonormal_mFourier (d:=ι))) 0 w
  simpa only [mFourierLp,ContinuousMap.inner_toLp,mFourier_zero,
    ContinuousMap.one_apply,map_one,mul_one,one_mul,eq_comm (a:=(0:ι→ℤ))] using h
/-- Weyl's criterion for arbitrary varying cosets of finite subgroups of a fixed torus,
with the annihilator-escape hypothesis given exactly at each nonzero character. -/
theorem fibre_coset_haar (G:ℕ→AddSubgroup (UnitAddTorus ι)) [∀n,Fintype (G n)]
    (o:ℕ→UnitAddTorus ι)
    (esc:∀w:ι→ℤ,w≠0→∀ᶠ n in atTop,∃g:G n,mFourier w g.val≠1)
    (f:C(UnitAddTorus ι, ℂ)):
    Tendsto (fun n=>torusAverage (G n) (o n) f) atTop (𝓝 (torusIntegral f)):=by
  classical
  apply fourier_eventual_test _ _ (fun n=>torusAverage_bound (G n) (o n)) torusIntegral_bound _ f
  intro w
  rw [haar_monomial]
  by_cases hw:w=0
  · subst w
    filter_upwards with n
    change (∑g:G n,(mFourier (0:ι→ℤ)) (o n+g.val))/(Fintype.card (G n):ℂ)=_
    simp [mFourier_zero,Fintype.card_ne_zero]
  · filter_upwards [esc w hw] with n hn
    change (∑g:G n,(mFourier w) (o n+g.val))/(Fintype.card (G n):ℂ)=_
    rw [coset_character_zero (G n) (o n) w hn,zero_div,ite_eq_right hw]
#print axioms fibre_coset_haar
#print axioms torusAverage_bound
#print axioms haar_monomial
end EhrhartCluster
