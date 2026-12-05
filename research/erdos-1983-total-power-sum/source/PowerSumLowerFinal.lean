module
public import PowerSumLowerRemainder
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
set_option maxHeartbeats 400000
namespace Erdos1983PowerSum
open Polynomial Finset Set MeasureTheory intervalIntegral
open scoped BigOperators Classical Interval

def integratingPolynomial {n : ℕ} (z : Fin n → ℂ) : ℂ[X] :=
  ∑ k ∈ range n, C (powerSum z (k+1) / ((k+1:ℕ):ℂ)) * X^(k+1)

theorem integratingPolynomial_derivative {n : ℕ} (z : Fin n → ℂ) :
    (integratingPolynomial z).derivative = sumDerivative z := by
  unfold integratingPolynomial sumDerivative
  rw [Polynomial.derivative_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Polynomial.derivative_C_mul_X_pow,Nat.add_sub_cancel]
  have hne : ((k+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [div_mul_cancel₀ _ hne]

theorem integratingPolynomial_eval_zero {n : ℕ} (z : Fin n → ℂ) :
    (integratingPolynomial z).eval 0 = 0 := by
  simp [integratingPolynomial,Polynomial.eval_finsetSum]

theorem integratingPolynomial_eval_le {n : ℕ} (z : Fin n → ℂ) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(integratingPolynomial z).eval (t:ℂ)‖ ≤ powerTotal z := by
  unfold integratingPolynomial powerTotal
  rw [Polynomial.eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ht]
  have h1 : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_pos k)
  have h0 := norm_nonneg (powerSum z (k+1))
  have hdiv : ‖powerSum z (k+1)‖ / ((k+1:ℕ):ℝ) ≤ ‖powerSum z (k+1)‖ := by
    apply div_le_self h0 h1
  calc
    _ ≤ (‖powerSum z (k+1)‖ / ((k+1:ℕ):ℝ))*1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ ht ht1) (by positivity)
    _ ≤ _ := by simpa only [mul_one] using hdiv

/-- The finite Newton identity and the integrating factor yield the literal
universal lower bound, without any restrictions on the other roots. -/
theorem universal_total_bound_normalized {n : ℕ} (z : Fin n → ℂ) (h : ∃ i, z i=1) :
    (n:ℝ)+1 ≤ powerTotal z * Real.exp (2*powerTotal z) := by
  let S := powerTotal z
  let P := recipPolynomial z
  let Q := integratingPolynomial z
  let R := newtonRemainder z
  let F : ℝ → ℂ := fun t => Complex.exp (Q.eval (t:ℂ))*P.eval (t:ℂ)
  let F' : ℝ → ℂ := fun t => Complex.exp (Q.eval (t:ℂ))*R.eval (t:ℂ)
  have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    have hd := ((Q.hasDerivAt (t:ℂ)).cexp.mul (P.hasDerivAt (t:ℂ))).comp_ofReal
    convert hd using 1
    simp only [F',R,newtonRemainder,Polynomial.eval_mul,Polynomial.eval_add,
      P,Q,integratingPolynomial_derivative]
    ring
  have hc : Continuous F' := by
    dsimp [F']
    have hQ : Continuous (fun t : ℝ => Q.eval (t:ℂ)) :=
      continuous_iff_continuousAt.mpr (fun t => ((Q.hasDerivAt (t:ℂ)).comp_ofReal).continuousAt)
    have hR : Continuous (fun t : ℝ => R.eval (t:ℂ)) :=
      continuous_iff_continuousAt.mpr (fun t => ((R.hasDerivAt (t:ℂ)).comp_ofReal).continuousAt)
    exact (Complex.continuous_exp.comp hQ).mul hR
  have h0 : F 0 = 1 := by
    have hp : P.eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact recipPolynomial_coeff_zero z
    simp [F,Q,integratingPolynomial_eval_zero,hp]
  have h1 : F 1 = 0 := by
    have hp : P.eval 1 = 0 := recipPolynomial_eval_one z h
    simp [F,hp]
  have hi : (∫ t in (0:ℝ)..1, F' t) = F 1 - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hc.intervalIntegrable 0 1)
  rw [h0,h1,zero_sub] at hi
  have hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖F' t‖ ≤ (S*Real.exp (2*S))*t^n := by
    intro t ht
    have hq : ‖Q.eval (t:ℂ)‖ ≤ S := integratingPolynomial_eval_le z ht.1 ht.2
    have hexp : ‖Complex.exp (Q.eval (t:ℂ))‖ ≤ Real.exp S :=
      (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hq)
    have hr : ‖R.eval (t:ℂ)‖ ≤ t^n*(S*Real.exp S) :=
      newtonRemainder_eval_le z ht.1 ht.2
    change ‖Complex.exp (Q.eval (t:ℂ))*R.eval (t:ℂ)‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ Real.exp S * (t^n*(S*Real.exp S)) :=
        mul_le_mul hexp hr (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [show 2*S=S+S by ring, Real.exp_add]; ring
  let C : ℝ := S*Real.exp (2*S)
  let G : ℝ → ℝ := fun t => C*t^n
  have hG : Continuous G := continuous_const.mul (continuous_id.pow _)
  have hm : (∫ t in (0:ℝ)..1, ‖F' t‖) ≤ ∫ t in (0:ℝ)..1, G t :=
    intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ) ≤ 1 by norm_num)
      (hc.norm.intervalIntegrable 0 1) (hG.intervalIntegrable 0 1) hb
  have hnrm : ‖∫ t in (0:ℝ)..1, F' t‖ ≤ ∫ t in (0:ℝ)..1, ‖F' t‖ :=
    intervalIntegral.norm_integral_le_integral_norm
      (μ:=volume) (f:=F') (show (0:ℝ) ≤ 1 by norm_num)
  rw [hi,norm_neg,norm_one] at hnrm
  have hkey : (1:ℝ) ≤ ∫ t in (0:ℝ)..1, G t := hnrm.trans hm
  let V : ℝ → ℝ := fun t => (C/((n+1:ℕ):ℝ))*t^(n+1)
  have hV : ∀ t : ℝ, HasDerivAt V (G t) t := by
    intro t
    have hd := (hasDerivAt_pow (n+1) t).const_mul (C/((n+1:ℕ):ℝ))
    have hne : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    convert hd using 1
    dsimp [G]
    rw [← mul_assoc, div_mul_cancel₀ _ hne]
  have hiG := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(0:ℝ)) (b:=1) (fun t _ => hV t) (hG.intervalIntegrable 0 1)
  have he : V 1 - V 0 = C/((n+1:ℕ):ℝ) := by simp [V]
  rw [hiG,he] at hkey
  have hout := (le_div_iff₀ (show (0:ℝ) < ((n+1:ℕ):ℝ) by positivity)).mp hkey
  simpa [C,S] using hout

#print axioms universal_total_bound_normalized
end Erdos1983PowerSum
