module
public import PowerSumLowerFinal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace Erdos1983PowerSum
open Filter Real
open scoped Topology Asymptotics

theorem universal_total_bound {n : ℕ} (z : Fin n→ℂ) (h : ∃i,‖z i‖=1) :
    (n:ℝ)+1≤powerTotal z*Real.exp (2*powerTotal z) := by
  obtain ⟨i,hi⟩:=h
  have hne : z i≠0 := by intro he; simp [he] at hi
  let a := (z i)⁻¹
  have ha : ‖a‖=1 := by rw [show a=(z i)⁻¹ by rfl,norm_inv,hi,inv_one]
  have hunit : ∃j,a*z j=1 := ⟨i,inv_mul_cancel₀ hne⟩
  have hb := universal_total_bound_normalized (fun j=>a*z j) hunit
  rwa [powerTotal_rotate z ha] at hb

/-- Small logarithms compared with any fixed positive power, on actual
integer degrees. -/
theorem eventually_log_le_rpow_mul {δ C : ℝ} (hδ : 0<δ) (hC : 0<C) :
    ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ) ≤ C*(n:ℝ)^δ := by
  have ht : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := ((isLittleO_log_rpow_atTop hδ).comp_tendsto ht).bound hC
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn h1
  have hn' : (1:ℝ)≤(n:ℝ) := by exact_mod_cast h1
  change ‖Real.log (n:ℝ)‖≤C*‖(n:ℝ)^δ‖ at hn
  rw [Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hn
  exact hn

theorem eventually_log_ge (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C≤Real.log (n:ℝ) :=
  (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop C

theorem sharp_universal_lower (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z : Fin n→ℂ, (∃i,‖z i‖=1) →
      (1/2-ε)*Real.log (n:ℝ)≤powerTotal z := by
  filter_upwards [eventually_log_le_rpow_mul (δ:=2*ε) (C:=1/2)
      (by positivity) (by norm_num), eventually_ge_atTop (2:ℕ)] with n hlog hn z hz
  let L:=Real.log (n:ℝ)
  let S:=powerTotal z
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hL : 0<L := Real.log_pos hn1
  have hS : 0≤S := powerTotal_nonneg z
  have hbound : (n:ℝ)+1≤S*Real.exp (2*S) := universal_total_bound z hz
  by_contra! hbad
  change S<(1/2-ε)*L at hbad
  have hSL : S≤L := by nlinarith [mul_pos hε hL]
  have he : Real.exp (2*S)≤(n:ℝ)^(1-2*ε) := by
    rw [Real.rpow_def_of_pos hn0]
    apply Real.exp_le_exp.mpr
    nlinarith
  have he2 : (n:ℝ)^(1-2*ε)*(n:ℝ)^(2*ε)=n := by
    rw [←Real.rpow_add hn0,show 1-2*ε+2*ε=1 by ring,Real.rpow_one]
  have htmp : S*Real.exp (2*S)≤(n:ℝ)/2 := by
    calc
      _ ≤ L*(n:ℝ)^(1-2*ε) := mul_le_mul hSL he (Real.exp_pos _).le hL.le
      _ ≤ ((1/2)*(n:ℝ)^(2*ε))*(n:ℝ)^(1-2*ε) :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hn0.le _)
      _ = _ := by rw [mul_assoc,mul_comm ((n:ℝ)^(2*ε)),he2]; ring
  linarith

#print axioms universal_total_bound
#print axioms sharp_universal_lower

end Erdos1983PowerSum
