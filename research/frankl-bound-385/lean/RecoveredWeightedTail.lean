import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Real
namespace FranklRecovery.Tail

/-- Weighted two-term Cauchy, with no hidden bound on M.  In our application M is
1 - mean(x) + K^2 * E[h(x)]; it is not fixed at Peng's .2-entropy-cut value. -/
theorem weighted {M μ A a b c g : ℝ} (hM:0<M) (hμ:0<μ) (hclip:b^2≤M*A) :
   (a*b+c*g)^2 ≤ (a^2*M+c^2/μ)*(A+μ*g^2) := by
  have Q : μ*M*(a*b+c*g)^2 ≤ (μ*a^2*M+c^2)*(b^2+μ*M*g^2) := by
    nlinarith only [sq_nonneg (a*μ*M*g-c*b)]
  have B : b^2+μ*M*g^2 ≤ M*(A+μ*g^2) := by nlinarith only [hclip]
  have H := Q.trans (mul_le_mul_of_nonneg_left B (show 0≤μ*a^2*M+c^2 by positivity))
  apply (le_of_mul_le_mul_left _ (mul_pos hμ hM))
  convert H using 1
  field_simp

/-- The exact transfer needed for the low-entropy tail of the .385 proof.
D is the pair defect, d the mean square-root diagonal defect, and g = sqrt(Q)*Eφ. -/
theorem pay {M μ A a b c g D d V : ℝ} (hM:0<M) (hμ:0<μ) (hV:0<V) (hd:0≤d)
    (hD:D≤d^2) (hclip:b^2≤M*A) (hpoint:Real.sqrt V*d≤a*b+c*g)
    (hden:0<a^2*M+c^2/μ) :
    V/(a^2*M+c^2/μ)*D ≤ A+μ*g^2 := by
  have hleft:0≤Real.sqrt V*d := mul_nonneg (Real.sqrt_nonneg _) hd
  have H := (sq_le_sq₀ hleft (hleft.trans hpoint)).mpr hpoint
  have T := H.trans (weighted hM hμ hclip)
  have E : (Real.sqrt V*d)^2 = V*d^2 := by rw [mul_pow, Real.sq_sqrt hV.le]
  rw [E] at T
  have U := (mul_le_mul_of_nonneg_left hD hV.le).trans T
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hden).mpr (by simpa only [mul_comm (A+μ*g^2) _] using U)

#print axioms weighted
#print axioms pay
end FranklRecovery.Tail
