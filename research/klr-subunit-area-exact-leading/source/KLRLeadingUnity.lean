module
public import KLRLeadingUnityMass
public import KLRLeadingDiskBound
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

namespace KLR2025
open Polynomial Finset MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal Topology

/-- Exact analytic upper comparison for the roots-of-unity example. -/
theorem leading_unity_bound {n:ℕ}(hn:0<n){t u:ℝ}(ht:0<t)(ht1:t<1)
    (hu:0<u)(hpow:1+t≤u^n) :
    (n:ℝ)*evalLemArea (X^n-1:Polynomial ℂ) t ≤ u^2*leadingConstant t := by
  let P : Polynomial ℂ := X^n-1
  let c : ℝ := u^2/(n:ℝ)
  let K : ℂ → ℝ := fun w => (‖(-1:ℂ)-w‖)⁻¹^2
  have hP : P.Monic := by
    simpa [P] using monic_X_pow_sub_C (1:ℂ) hn.ne'
  have hd : P.natDegree=n := by
    simpa [P] using (natDegree_X_pow_sub_C (n:=n) (1:ℂ))
  have hN:(0:ℝ)<n:=by exact_mod_cast hn
  have hc:0≤c:=by positivity
  have hpoint (w:ℂ)(hw:‖w‖<t)(hreg:RegularValue P w) :
      fiberDensity P w≤ ENNReal.ofReal (c*K w) :=
    leading_unity_mass hn ht ht1 hu hpow hw hreg
  have hL := leading_area_upper_lintegral hP hd hn hpoint
  have hnorm : t<‖(-1:ℂ)‖ := by simpa using ht1
  have hint : IntegrableOn (fun w => c*K w) (Metric.ball (0:ℂ) t) :=
    (leading_kernel_integrable ht hnorm).const_mul c
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℂ).restrict (Metric.ball 0 t)]
      (fun w => c*K w) := Eventually.of_forall (fun _ => mul_nonneg hc (sq_nonneg _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,integral_const_mul] at hL
  have hK : (∫ w in Metric.ball (0:ℂ) t, K w) = leadingConstant t := by
    unfold K leadingConstant
    rw [leading_kernel_integral ht hnorm]
    simp
  rw [hK] at hL
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
  rw [ENNReal.toReal_ofReal (mul_nonneg hc (leadingConstant_pos ht ht1).le)] at hreal
  change evalLemArea P t ≤ c*leadingConstant t at hreal
  have h2 := mul_le_mul_of_nonneg_left hreal hN.le
  have he : (n:ℝ)*(c*leadingConstant t)=u^2*leadingConstant t := by
    unfold c
    field_simp [hN.ne']
  rwa [he] at h2

/-- Choose actual unit-circle roots independently of the level. -/
def unityRoots (n:ℕ) : Fin n→ℂ :=
  fun i => (Complex.exp (2*Real.pi*Complex.I/(n:ℂ)))^i.val

theorem unityRoots_norm (n:ℕ) (i:Fin n) : ‖unityRoots n i‖=1 := by
  have hn : 0<n := Nat.zero_lt_of_lt i.isLt
  unfold unityRoots
  have h := Complex.isPrimitiveRoot_exp n hn.ne'
  rw [norm_pow,h.norm'_eq_one hn.ne',one_pow]

theorem unityRoots_polynomial (n:ℕ)(hn:0<n) :
    rootPolynomial (unityRoots n)=(X^n-1:Polynomial ℂ) :=
  rootPolynomial_primitive hn (Complex.isPrimitiveRoot_exp n hn.ne')

/-- For each u>1, all sufficiently large degrees obey the explicit sharp
upper comparison u² times the limiting constant. -/
theorem leading_unity_eventual {t u:ℝ}(ht:0<t)(ht1:t<1)(hu:1<u) :
    ∀ᶠ n:ℕ in atTop,(n:ℝ)*evalLemArea (rootPolynomial (unityRoots n)) t
      ≤ u^2*leadingConstant t := by
  have hp := (tendsto_pow_atTop_atTop_of_one_lt hu).eventually_ge_atTop (1+t)
  filter_upwards [hp,eventually_ge_atTop (1:ℕ)] with n hnPow hn
  rw [unityRoots_polynomial n (by omega)]
  exact leading_unity_bound (by omega) ht ht1 (by linarith) hnPow

end KLR2025
