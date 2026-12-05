module
public import KLRBase
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset Metric InnerProductSpace
open scoped BigOperators Classical ComplexConjugate
set_option maxHeartbeats 500000

/-- Reflect each actual root factor through the unit circle. -/
def sweptPolynomial {n:ℕ} (a:Fin n→ℂ) : Polynomial ℂ :=
  ∏ i : Fin n, (1-C (conj (a i))*X)

@[simp] theorem sweptPolynomial_eval {n:ℕ} (a:Fin n→ℂ) (z:ℂ):
    (sweptPolynomial a).eval z=∏ i : Fin n, (1-conj (a i)*z) := by
  simp [sweptPolynomial,Polynomial.eval_prod]

theorem sweptPolynomial_norm {n:ℕ} (a:Fin n→ℂ) (z:ℂ):
    ‖(sweptPolynomial a).eval z‖=∏ i : Fin n, ‖1-conj (a i)*z‖ := by
  rw [sweptPolynomial_eval,norm_prod]

@[simp] theorem sweptPolynomial_eval_zero {n:ℕ} (a:Fin n→ℂ):
    (sweptPolynomial a).eval 0=1 := by simp

private theorem reflection_sq (a z:ℂ):
    ‖1-conj a*z‖^2-‖z-a‖^2=(1-‖a‖^2)*(1-‖z‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,
    Complex.conj_im,Complex.one_re,Complex.one_im]
  ring

theorem reflection_norm_le {a z:ℂ} (ha:‖a‖≤1)(hz:‖z‖≤1):
    ‖z-a‖≤‖1-conj a*z‖ := by
  have ha' : 0≤1-‖a‖^2:=by nlinarith [norm_nonneg a]
  have hz' : 0≤1-‖z‖^2:=by nlinarith [norm_nonneg z]
  have hs:=reflection_sq a z
  have hsq:‖z-a‖^2≤‖1-conj a*z‖^2:=by
    linarith [mul_nonneg ha' hz']
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem reflection_norm_lower {a z:ℂ} :
    1-‖a‖*‖z‖≤‖1-conj a*z‖ := by
  have h:=norm_add_le (1-conj a*z) (conj a*z)
  rw [sub_add_cancel,norm_one,norm_mul,Complex.norm_conj] at h
  linarith

theorem rootPolynomial_zero_le_one_root {n:ℕ} {a:Fin n→ℂ}
    (ha:∀i,‖a i‖≤1)(i:Fin n):
    ‖(rootPolynomial a).eval 0‖≤‖a i‖ := by
  rw [rootPolynomial_norm]
  simp only [zero_sub,norm_neg]
  rw [←Finset.mul_prod_erase Finset.univ (fun j=>‖a j‖) (Finset.mem_univ i)]
  have h:(∏ j∈Finset.univ.erase i,‖a j‖)≤1:=by
    calc
      _≤∏ j∈Finset.univ.erase i,(1:ℝ):=Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>ha j)
      _=1:=by simp
  exact mul_le_of_le_one_right (norm_nonneg _) h

theorem rootPolynomial_zero_le_one {n:ℕ} {a:Fin n→ℂ}
    (ha:∀i,‖a i‖≤1):
    ‖(rootPolynomial a).eval 0‖≤1 := by
  rw [rootPolynomial_norm]
  simp only [zero_sub,norm_neg]
  calc
    _≤∏j:Fin n,(1:ℝ):=Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>ha j)
    _=1:=by simp

theorem sweptPolynomial_lower {n:ℕ} {a:Fin n→ℂ}
    (ha:∀i,‖a i‖≤1) {z:ℂ}(hz:‖z‖≤1/2):
    (1/2:ℝ)^n≤‖(sweptPolynomial a).eval z‖ := by
  rw [sweptPolynomial_norm]
  calc
    _=∏i:Fin n,(1/2:ℝ):=by simp
    _≤_:=by
      apply Finset.prod_le_prod₀
      · intro i hi
        norm_num
      · intro i hi
        have hh:=reflection_norm_lower (a:=a i) (z:=z)
        have hm:=mul_le_mul_of_nonneg_right (ha i) (norm_nonneg z)
        linarith

/-- One sufficiently central root produces a uniform strict multiplicative
margin, while every other actual root factor is bounded by its reflection. -/
theorem swept_deep_margin {n:ℕ}{a:Fin n→ℂ}{t:ℝ}
    (ht0:0<t)(ht1:t≤1)(ha:∀i,‖a i‖≤1)
    {i:Fin n}(hi:‖a i‖≤t/20){z:ℂ}(hz:‖z‖≤t/40):
    ‖(rootPolynomial a).eval z‖≤t/5*‖(sweptPolynomial a).eval z‖ := by
  rw [rootPolynomial_norm,sweptPolynomial_norm]
  rw [←Finset.mul_prod_erase Finset.univ (fun j=>‖z-a j‖) (Finset.mem_univ i),
    ←Finset.mul_prod_erase Finset.univ (fun j=>‖1-conj (a j)*z‖) (Finset.mem_univ i)]
  have hsmall:‖z-a i‖≤t/5*‖1-conj (a i)*z‖:=by
    have htri:=norm_sub_le z (a i)
    have hlow:=reflection_norm_lower (a:=a i) (z:=z)
    have hmul:=mul_le_mul_of_nonneg_right (ha i) (norm_nonneg z)
    have hhalf:1/2≤‖1-conj (a i)*z‖:=by linarith
    have hh:=mul_le_mul_of_nonneg_left hhalf (show 0≤t/5 by positivity)
    linarith
  have hrest:(∏j∈Finset.univ.erase i,‖z-a j‖)≤
      ∏j∈Finset.univ.erase i,‖1-conj (a j)*z‖:=by
    exact Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
      (fun j _=>reflection_norm_le (ha j) (by linarith))
  calc
    _≤(t/5*‖1-conj (a i)*z‖)*(∏j∈Finset.univ.erase i,‖1-conj (a j)*z‖):=
      mul_le_mul hsmall hrest (Finset.prod_nonneg (fun _ _=>norm_nonneg _)) (by positivity)
    _=_:=by ring

/-- An actual zero-free polynomial log is harmonic, including on closed disks. -/
theorem harmonic_log_poly {P:Polynomial ℂ}{S:Set ℂ}
    (hne:∀z∈S,P.eval z≠0):HarmonicOnNhd (fun z=>Real.log ‖P.eval z‖) S := by
  intro z hz
  have ha : AnalyticAt ℂ (fun z=>P.eval z) z :=
    (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) P) z (Set.mem_univ z)
  exact ha.harmonicAt_log_norm (hne z hz)

#print axioms swept_deep_margin
#print axioms harmonic_log_poly
end KLR2025
