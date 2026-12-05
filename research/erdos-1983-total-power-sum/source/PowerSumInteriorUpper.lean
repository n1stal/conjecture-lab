module
public import PowerSumInteriorPoly
public import PowerSumInteriorMoments
public import PowerSumInteriorRatioLower
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace Erdos1983PowerSum
open Finset Real
open scoped BigOperators Classical

theorem interior_finite_upper {n r : ℕ} {q M : ℝ} (hr : r<n)
    (hq0 : 0<q) (hq1 : q<1) (hM : 1≤M) (hrq : (r:ℝ)*q≤M)
    (htail : 1≤((n-r:ℕ):ℝ)*q) (hsmall : 4*M<(n:ℝ)) :
    ∃ z : Fin n→ℂ, Inside z ∧ powerTotal z ≤ (n:ℝ)*q/(1-q)+
      (n:ℝ)*(4*M+2)*(M+1)/(((1+q)/(1-q))^r) := by
  obtain ⟨m,hmr,hme,hmM,hratio⟩:=interior_ratio_large hr hq0 hq1 hM hrq htail
  have hmn : m<n := hmr.trans_lt hr
  have hhalf : 2*m<n := by
    have hh : (2:ℝ)*(m:ℝ)<(n:ℝ) := by linarith
    exact_mod_cast hh
  obtain ⟨hc,z,hz,he⟩:=interior_construct (n:=n) (q:=q) hme hmn hq0 hq1
  refine ⟨z,hz,?_⟩
  have hGeom : (∑ j∈range n,q^(j+1)) ≤ q/(1-q) := by
    have hden : 0<1-q := sub_pos.mpr hq1
    have hsum : (∑ j∈range n,q^j) ≤ 1/(1-q) := by
      apply (le_div_iff₀ hden).mpr
      rw [geom_sum_mul_neg]
      linarith [pow_nonneg hq0.le n]
    simp_rw [pow_succ']
    rw [←mul_sum]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hsum hq0.le
  have hE : 0<((1+q)/(1-q))^r := by positivity
  have hK : 0<(4*M+2)*(M+1) := by positivity
  have hi : (ratioAtOne n m q)⁻¹ ≤ ((4*M+2)*(M+1))/(((1+q)/(1-q))^r) := by
    apply (le_div_iff₀ hE).mpr
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ hc).mpr
    exact hratio
  rw [corrected_powerTotal hhalf hq0.le hc z he]
  have hn0 : 0≤(n:ℝ) := by positivity
  have hk : ((n-m:ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast Nat.sub_le n m
  have h1 := mul_le_mul_of_nonneg_left hGeom hn0
  have h2 := (mul_le_mul_of_nonneg_right hk (inv_nonneg.mpr hc.le)).trans
      (mul_le_mul_of_nonneg_left hi hn0)
  calc
    _ ≤ (n:ℝ)*(q/(1-q)) + (n:ℝ)*((4*M+2)*(M+1)/(((1+q)/(1-q))^r)) := add_le_add h1 h2
    _ = _ := by ring

/-- A lower bound on the logarithm of the Pascal-ratio base with the sharp
linear coefficient two as q tends to zero. -/
theorem ratio_log_lower {q : ℝ} (hq0 : 0<q) (hq1 : q<1) :
    (2-q)*q≤Real.log ((1+q)/(1-q)) := by
  have hp : 0<1+q := by linarith
  have hm : 0<1-q := by linarith
  rw [Real.log_div hp.ne' hm.ne']
  have h1 := Real.one_sub_inv_le_log_of_pos hp
  have h2 := Real.log_le_sub_one_of_pos hm
  have h3 : q-q^2≤1-(1+q)⁻¹ := by
    apply (le_of_mul_le_mul_right _ hp)
    have hh : (1-(1+q)⁻¹)*(1+q)=q := by field_simp [hp.ne'] <;> ring
    rw [hh]
    nlinarith [pow_nonneg hq0.le 3]
  nlinarith

end Erdos1983PowerSum
