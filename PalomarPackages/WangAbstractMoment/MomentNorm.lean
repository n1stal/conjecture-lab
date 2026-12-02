module
public import MomentCheb
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
open Polynomial Real Set MeasureTheory
namespace WangMomentSharp

theorem interval_near_maximum (p:ℝ[X]) (n:ℕ) (hn:1≤n) (L M:ℝ)
    (hL:0<L) (hM:0<M) (hd:p.natDegree≤n)
    (hb:∀ x∈Icc 0 L, |p.eval x|≤M)
    (t:ℝ) (ht:t∈Icc 0 L) (hmax:|p.eval t|=M) :
    ∃ u:ℝ, 0≤u ∧ u+L/(8*(n:ℝ)^2)≤L ∧
      ∀ x∈Icc u (u+L/(8*(n:ℝ)^2)), M/2≤|p.eval x| := by
  let d := L/(8*(n:ℝ)^2)
  have hnR : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn2 : 0<(n:ℝ)^2 := by positivity
  have hd0 : 0<d := by dsimp[d]; positivity
  have hdhalf : d≤L/2 := by
    dsimp[d]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<8*(n:ℝ)^2)).2
    have h1 : 1≤(n:ℝ)^2 := by nlinarith
    nlinarith [mul_nonneg hL.le (sub_nonneg.mpr h1)]
  have hnear(x:ℝ)(hx:x∈Icc 0 L)(hxt:|x-t|≤d) : M/2≤|p.eval x| := by
    have hderiv (z:ℝ) (hz:z∈Icc 0 L) : ‖deriv (fun y=>p.eval y) z‖ ≤ 4*M*(n:ℝ)^2/L := by
      rw [p.deriv, Real.norm_eq_abs, le_div_iff₀ hL]
      exact interval_derivative_bound p n L M hL hM hd hb z hz
    have hLip := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _=> (p.hasDerivAt z).differentiableAt) hderiv (convex_Icc (0:ℝ) L) ht hx
    simp only [Real.norm_eq_abs] at hLip
    have hB := mul_le_mul_of_nonneg_left hxt (show 0≤4*M*(n:ℝ)^2/L by positivity)
    have hc : 4*M*(n:ℝ)^2/L*d=M/2 := by dsimp[d]; field_simp; ring
    rw [hc] at hB
    have habs := abs_sub_abs_le_abs_sub (p.eval t) (p.eval x)
    rw [hmax, abs_sub_comm (p.eval t) (p.eval x)] at habs
    linarith
  change ∃u:ℝ,0≤u ∧ u+d≤L ∧ ∀x∈Icc u (u+d), M/2≤|p.eval x|
  by_cases h : t+d≤L
  · refine ⟨t,ht.1,h,?_⟩
    intro x hx
    apply hnear x ⟨ht.1.trans hx.1,hx.2.trans h⟩
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · have htD : 0≤t-d := by linarith [ht.2]
    refine ⟨t-d,htD,by linarith [ht.2],?_⟩
    intro x hx
    apply hnear x ⟨htD.trans hx.1,by linarith [hx.2,ht.2]⟩
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem weighted_square_integral_lower (p:ℝ[X]) (n:ℕ) (hn:1≤n) (L M:ℝ)
    (hL:0<L) (hM:0<M) (hd:p.natDegree≤n)
    (hb:∀ x∈Icc 0 L, |p.eval x|≤M)
    (t:ℝ) (ht:t∈Icc 0 L) (hmax:|p.eval t|=M) :
    M/6*(L/(8*(n:ℝ)^2))^3 ≤ ∫ x in (0:ℝ)..L, x^2 * |p.eval x| := by
  obtain ⟨u,hu,huL,hm⟩ := interval_near_maximum p n hn L M hL hM hd hb t ht hmax
  let d:=L/(8*(n:ℝ)^2)
  have hd0:0<d:=by dsimp[d]; positivity
  have hle:u≤u+d:=by linarith
  have hfc:Continuous (fun x:ℝ=>x^2 * |p.eval x|):=(continuous_id.pow _).mul p.continuous.abs
  have hgc:Continuous (fun x:ℝ=>M/2*x^2):=continuous_const.mul (continuous_id.pow _)
  calc
    _ ≤ (∫ x in u..u+d, M/2*x^2) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num only [Nat.cast_ofNat, Nat.reduceAdd]
      change M/6*d^3≤M/2*(((u+d)^3-u^3)/3)
      nlinarith [mul_nonneg (by positivity : 0≤M*3*u^2) hd0.le,
        mul_nonneg (by positivity : 0≤M*3*u) (sq_nonneg d)]
    _ ≤ (∫ x in u..u+d, x^2 * |p.eval x|) := by
      apply intervalIntegral.integral_mono_on hle (hgc.intervalIntegrable ..) (hfc.intervalIntegrable ..)
      intro x hx
      rw [mul_comm (M/2)]
      exact mul_le_mul_of_nonneg_left (hm _ hx) (sq_nonneg x)
    _ ≤ _ := intervalIntegral.integral_mono_interval hu hle huL
      (Filter.Eventually.of_forall fun x=>mul_nonneg (sq_nonneg _) (abs_nonneg _))
      (hfc.intervalIntegrable ..)

#print axioms weighted_square_integral_lower
end WangMomentSharp
