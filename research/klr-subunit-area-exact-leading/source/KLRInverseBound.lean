module
public import KLRInverseAlgebra
public import KLRHarmonicCases
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset
open scoped BigOperators Classical
set_option maxHeartbeats 500000

/-- Uniform inverse derivative mass from the true inverse-fibre identity
and actual Euclidean distance from the origin. -/
theorem klr_inverse_mass {n:ℕ}{a:Fin n→ℂ}{t:ℝ}
    (hn:0<n)(ht0:0<t)(ht1:t≤1)(ha:∀i,‖a i‖≤1)
    (hfar:∀z:ℂ,‖z‖≤klrScale a t/40→t/2<‖(rootPolynomial a).eval z‖)
    {w:ℂ}(hw:‖w‖<t/2)(hreg:RegularValue (rootPolynomial a) w):
    1/(3600*(n:ℝ))≤∑z∈fiberRoots (rootPolynomial a) w,
      (‖(rootPolynomial a).derivative.eval z‖)⁻¹^2 := by
  let P:=rootPolynomial a
  let B:=klrScale a t
  let S:=fiberRoots P w
  let f (z:ℂ):ℝ:=(‖P.derivative.eval z‖)⁻¹
  have hB:=klrScale_bounds ht0 ht1 ha
  have hB0:0<B:=hB.1
  have hP:P.Monic:=rootPolynomial_monic a
  have hd:P.natDegree=n:=rootPolynomial_degree a
  have hmem (z:ℂ)(hz:z∈S):P.eval z=w:=(mem_fiberRoots hP hd hn).mp hz
  have hnorm (z:ℂ)(hz:z∈S):B/40<‖z‖:=by
    by_contra! h
    have hf:=hfar z h
    rw [show (rootPolynomial a).eval z=P.eval z by rfl,hmem z hz] at hf
    linarith
  have hC:P.eval 0≠w:=by
    intro he
    have h:=hfar 0 (by rw [norm_zero];positivity)
    rw [show (rootPolynomial a).eval 0=P.eval 0 by rfl,he] at h
    linarith
  have hD:‖P.eval 0-w‖≤3*B/2:=by
    have h:=norm_sub_le (P.eval 0) w
    have hBv:‖P.eval 0‖≤B:=hB.2.2.2
    have hBt:t≤B:=hB.2.1
    linarith
  have hD0:0<‖P.eval 0-w‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hC)
  have hsum: (∑ z∈S,(z*P.derivative.eval z)⁻¹)=-(P.eval 0-w)⁻¹:=
    fiber_sum_inverse hP hd hn hreg hC
  have hN:=norm_sum_le S (fun z=>(z*P.derivative.eval z)⁻¹)
  rw [hsum,norm_neg,norm_inv] at hN
  have hbound:‖P.eval 0-w‖⁻¹≤(40/B)*(∑ z∈S,f z):=by
    calc
      _≤∑ z∈S,‖(z*P.derivative.eval z)⁻¹‖:=hN
      _≤∑ z∈S,(40/B)*f z:=by
        apply Finset.sum_le_sum
        intro z hz
        rw [norm_inv,norm_mul,mul_inv_rev]
        have hpos:0<‖z‖:=lt_trans (by positivity) (hnorm z hz)
        have hi:‖z‖⁻¹≤(B/40)⁻¹:=(inv_le_inv₀ hpos (by positivity)).mpr (hnorm z hz).le
        have hi':‖z‖⁻¹≤40/B:=by simpa only [inv_div] using hi
        dsimp[f]
        rw [mul_comm (‖P.derivative.eval z‖)⁻¹]
        exact mul_le_mul_of_nonneg_right hi' (by positivity)
      _=_:=by rw [Finset.mul_sum]
  have hlo:(3*B/2)⁻¹≤‖P.eval 0-w‖⁻¹:=
    (inv_le_inv₀ (by positivity) hD0).mpr hD
  have hsumlo:1/60≤∑ z∈S,f z:=by
    have h:=hlo.trans hbound
    have hm:=mul_le_mul_of_nonneg_left h hB0.le
    have he1:B*(3*B/2)⁻¹=2/3:=by field_simp [hB0.ne']
    have he2:B*(40/B*(∑ z∈S,f z))=40*(∑ z∈S,f z):=by
      field_simp [hB0.ne']
    rw [he1,he2] at hm
    linarith
  have hsc:S.card=n:=fiberRoots_reg_card hP hd hn hreg
  have hCS:=sq_sum_le_card_mul_sum_sq (s:=S) (f:=f)
  rw [hsc] at hCS
  have hsq: (1/60:ℝ)^2≤(∑z∈S,f z)^2:=
    pow_le_pow_left₀ (by norm_num) hsumlo 2
  have hN0:(0:ℝ)<n:=by exact_mod_cast hn
  have hprod: (1/3600:ℝ)≤(n:ℝ)*∑z∈S,f z^2:=by
    have h:=hsq.trans hCS
    norm_num at h
    exact h
  change 1/(3600*(n:ℝ))≤∑z∈S,f z^2
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

#print axioms klr_inverse_mass
end KLR2025
