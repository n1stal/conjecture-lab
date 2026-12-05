module

public import OriginBase

@[expose] public section

noncomputable section

namespace Erdos1976Origin

open Complex Polynomial

def cubicQ (y : ℝ) : ℝ := y^3+(1+eps)*y^2+(-2+13*eps)*y-1+75*eps

private theorem cubicQ_roots :
    ∃ u v w : ℝ, -2 < u ∧ u < -1 ∧ -1 < v ∧ v < 0 ∧ 0 < w ∧ w < 2 ∧
      cubicQ u = 0 ∧ cubicQ v = 0 ∧ cubicQ w = 0 := by
  have hc : Continuous cubicQ := by unfold cubicQ; fun_prop
  have h₁ : cubicQ (-2) < 0 := by norm_num [cubicQ,eps]
  have h₂ : 0 < cubicQ (-1) := by norm_num [cubicQ,eps]
  have h₃ : cubicQ 0 < 0 := by norm_num [cubicQ,eps]
  have h₄ : 0 < cubicQ 2 := by norm_num [cubicQ,eps]
  obtain ⟨u,hu₁,hu₂,hu⟩ := root_between hc (a := -2) (b := -1) (by norm_num) h₁ h₂
  obtain ⟨v,hv₁,hv₂,hv⟩ := root_between' hc (a := -1) (b := 0) (by norm_num) h₂ h₃
  obtain ⟨w,hw₁,hw₂,hw⟩ := root_between hc (a := 0) (b := 2) (by norm_num) h₃ h₄
  exact ⟨u,v,w,hu₁,hu₂,hv₁,hv₂,hw₁,hw₂,hu,hv,hw⟩

private theorem reciprocal_root_on_circle (z : ℂ) (hz : z ≠ 0) (y : ℝ)
    (hylo : -2 < y) (hyhi : y < 2) (hy : z+z⁻¹=(y : ℂ)) :
    ‖z‖=1 := by
  have hN : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  have hi := congrArg Complex.im hy
  simp only [Complex.add_im, Complex.inv_im, Complex.ofReal_im] at hi
  have hmul : z.im * (Complex.normSq z - 1) = 0 := by
    field_simp [hN] at hi
    nlinarith
  have hn : Complex.normSq z = 1 := by
    rcases mul_eq_zero.mp hmul with him | hn
    · have hquad : z^2 - (y : ℂ)*z+1=0 := by
        have h := congrArg (fun u : ℂ => u*z) hy
        simp only [add_mul, inv_mul_cancel₀ hz] at h
        linear_combination h
      have hr := congrArg Complex.re hquad
      simp [pow_two, Complex.mul_re, him] at hr
      have hp : 0 < (2-y)*(2+y) := mul_pos (by linarith) (by linarith)
      nlinarith [sq_nonneg (2*z.re-y)]
    · linarith
  rw [Complex.norm_def, hn]
  norm_num

/-- Every actual complex zero of the explicit monic polynomial lies on the unit circle. -/
theorem witness_roots_unit (z : ℂ) (hz : witness.eval z = 0) : ‖z‖ = 1 := by
  have hp : P z = 0 := by rw [eval_witness] at hz; exact neg_eq_zero.mp hz
  have hz0 : z ≠ 0 := by intro h; subst z; simpa using hp
  by_cases hz1 : z=1
  · simp [hz1]
  have hfac : P z=(1-z)*z^3*((z+z⁻¹)^3+(1+(eps : ℂ))*(z+z⁻¹)^2+
    (-2+13*(eps : ℂ))*(z+z⁻¹)-1+75*(eps : ℂ)) := by
    unfold P D
    field_simp [hz0]
    ring
  have hq : (z+z⁻¹)^3+(1+(eps : ℂ))*(z+z⁻¹)^2+
    (-2+13*(eps : ℂ))*(z+z⁻¹)-1+75*(eps : ℂ)=0 := by
    rw [hfac] at hp
    exact (mul_eq_zero.mp hp).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hz1)) (pow_ne_zero _ hz0))
  obtain ⟨u,v,w,hu₁,hu₂,hv₁,hv₂,hw₁,hw₂,hu,hv,hw⟩ := cubicQ_roots
  have huc : (u : ℂ)^3+(1+(eps : ℂ))*(u : ℂ)^2+(-2+13*(eps : ℂ))*(u : ℂ)+(-1+75*(eps : ℂ))=0 := by
    exact_mod_cast (show u^3+(1+eps)*u^2+(-2+13*eps)*u+(-1+75*eps)=0 by unfold cubicQ at hu; linarith)
  have hvc : (v : ℂ)^3+(1+(eps : ℂ))*(v : ℂ)^2+(-2+13*(eps : ℂ))*(v : ℂ)+(-1+75*(eps : ℂ))=0 := by
    exact_mod_cast (show v^3+(1+eps)*v^2+(-2+13*eps)*v+(-1+75*eps)=0 by unfold cubicQ at hv; linarith)
  have hwc : (w : ℂ)^3+(1+(eps : ℂ))*(w : ℂ)^2+(-2+13*(eps : ℂ))*(w : ℂ)+(-1+75*(eps : ℂ))=0 := by
    exact_mod_cast (show w^3+(1+eps)*w^2+(-2+13*eps)*w+(-1+75*eps)=0 by unfold cubicQ at hw; linarith)
  have huv : (u : ℂ) ≠ (v : ℂ) := by exact_mod_cast (show u≠v by linarith)
  have huw : (u : ℂ) ≠ (w : ℂ) := by exact_mod_cast (show u≠w by linarith)
  have hvw : (v : ℂ) ≠ (w : ℂ) := by exact_mod_cast (show v≠w by linarith)
  have hprod := cubic_factor _ _ _ _ _ _ huc hvc hwc huv huw hvw (z+z⁻¹)
  have hpz : (z+z⁻¹-(u : ℂ))*(z+z⁻¹-(v : ℂ))*(z+z⁻¹-(w : ℂ))=0 := by
    linear_combination hq - hprod
  rcases mul_eq_zero.mp hpz with huv' | hw'
  · rcases mul_eq_zero.mp huv' with hu' | hv'
    · exact reciprocal_root_on_circle z hz0 u hu₁ (by linarith) (sub_eq_zero.mp hu')
    · exact reciprocal_root_on_circle z hz0 v (by linarith) (by linarith) (sub_eq_zero.mp hv')
  · exact reciprocal_root_on_circle z hz0 w (by linarith) hw₂ (sub_eq_zero.mp hw')

end Erdos1976Origin
