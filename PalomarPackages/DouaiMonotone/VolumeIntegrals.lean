module
public import RidgeCorrespondence
public import SupportJacobian
public import SupportSlice
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section


namespace DouaiBarycentric
open DouaiSharp MeasureTheory Set ENNReal Finset

theorem integral_unit_pow (n:ℕ) :
    ∫ t in (0:ℝ)..1,t^n = (1:ℝ)/(n+1) := by
  have hderiv:∀ t∈Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun t:ℝ=>t^(n+1)/(n+1)) (t^n) t := by
    intro t _
    have h := (hasDerivAt_id t).pow (n+1)
    have hc:=h.mul_const ((n+1:ℝ)⁻¹)
    convert hc using 1
    · ext r; simp [div_eq_mul_inv]
    · simp [Nat.cast_add]
      field_simp
  have hcont:Continuous (fun t:ℝ=>t^n):=continuous_id.pow n
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp

theorem integral_unit_one_sub_pow (n:ℕ) :
    ∫ t in (0:ℝ)..1,(1-t)^n = (1:ℝ)/(n+1) := by
  have hderiv:∀ t∈Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun t:ℝ=>-((1-t)^(n+1))/(n+1)) ((1-t)^n) t := by
    intro t _
    have h := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).pow (n+1)
    have hc:=h.mul_const (-(n+1:ℝ)⁻¹)
    convert hc using 1
    · ext r
      dsimp
      ring
    · simp [Nat.cast_add]
      field_simp
  have hcont:Continuous (fun t:ℝ=>(1-t)^n):=(continuous_const.sub continuous_id).pow n
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp [div_eq_mul_inv]

theorem lintegral_unit_pow (n:ℕ) :
    ∫⁻ t in Set.Icc (0:ℝ) 1,ENNReal.ofReal (t^n) =
      ENNReal.ofReal ((1:ℝ)/(n+1)) := by
  have hc:Continuous (fun t:ℝ=>t^n):=continuous_id.pow n
  have hnon:0≤ᵐ[volume.restrict (Set.Icc (0:ℝ) 1)] (fun t:ℝ=>t^n) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
    exact pow_nonneg ht.1 _
  rw [←ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc hnon,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    integral_unit_pow]

theorem lintegral_unit_one_sub_pow (n:ℕ) :
    ∫⁻ t in Set.Icc (0:ℝ) 1,ENNReal.ofReal ((1-t)^n) =
      ENNReal.ofReal ((1:ℝ)/(n+1)) := by
  have hc:Continuous (fun t:ℝ=>(1-t)^n):=(continuous_const.sub continuous_id).pow n
  have hnon:0≤ᵐ[volume.restrict (Set.Icc (0:ℝ) 1)] (fun t:ℝ=>(1-t)^n) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
    exact pow_nonneg (sub_nonneg.mpr ht.2) _
  rw [←ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc hnon,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    integral_unit_one_sub_pow]

#print axioms lintegral_unit_pow
#print axioms lintegral_unit_one_sub_pow
end DouaiBarycentric


