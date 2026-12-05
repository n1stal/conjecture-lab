module
public import KLRInverseBound

@[expose] public section
noncomputable section
namespace KLR2025
open Polynomial Finset
open scoped BigOperators Classical
set_option maxHeartbeats 400000

/-- Exact inverse-fibre Cauchy bound, retaining the full dependence on the
constant term and actual regular value, rather than replacing them by a
uniform numerical factor. -/
theorem leading_fiber_mass {n:ℕ}{P:Polynomial ℂ}{r:ℝ}{w:ℂ}
    (hP:P.Monic)(hd:P.natDegree=n)(hn:0<n)(hr:0<r)
    (hreg:RegularValue P w)(hC:P.eval 0≠w)
    (hfar : ∀ z : ℂ, P.eval z = w → (r ≤ ‖z‖)) :
    r^2/((n:ℝ)*‖P.eval 0-w‖^2) ≤
      ∑z∈fiberRoots P w,(‖P.derivative.eval z‖)⁻¹^2 := by
  let S:=fiberRoots P w
  let f (z:ℂ):ℝ:=(‖P.derivative.eval z‖)⁻¹
  have hmem (z:ℂ)(hz:z∈S):P.eval z=w:=(mem_fiberRoots hP hd hn).mp hz
  have hD0:0<‖P.eval 0-w‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hC)
  have hsum : (∑ z∈S,(z*P.derivative.eval z)⁻¹)=-(P.eval 0-w)⁻¹ :=
    fiber_sum_inverse hP hd hn hreg hC
  have hN:=norm_sum_le S (fun z=>(z*P.derivative.eval z)⁻¹)
  rw [hsum,norm_neg,norm_inv] at hN
  have hb : ‖P.eval 0-w‖⁻¹≤r⁻¹*(∑z∈S,f z) := by
    calc
      _≤∑ z∈S,‖(z*P.derivative.eval z)⁻¹‖:=hN
      _≤∑ z∈S,r⁻¹*f z:=by
        apply Finset.sum_le_sum
        intro z hz
        rw [norm_inv,norm_mul,mul_inv_rev]
        have hz' := hfar z (hmem z hz)
        have hpos:0<‖z‖:=hr.trans_le hz'
        have hi:‖z‖⁻¹≤r⁻¹:=(inv_le_inv₀ hpos hr).mpr hz'
        dsimp[f]
        rw [mul_comm (‖P.derivative.eval z‖)⁻¹]
        exact mul_le_mul_of_nonneg_right hi (by positivity)
      _=_:=by rw [Finset.mul_sum]
  have hsumlo:r/‖P.eval 0-w‖≤∑z∈S,f z:=by
    have h:=mul_le_mul_of_nonneg_left hb hr.le
    rw [←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul] at h
    simpa only [div_eq_mul_inv] using h
  have hsc:S.card=n:=fiberRoots_reg_card hP hd hn hreg
  have hCS:=sq_sum_le_card_mul_sum_sq (s:=S) (f:=f)
  rw [hsc] at hCS
  have hsq: (r/‖P.eval 0-w‖)^2≤(∑z∈S,f z)^2 :=
    pow_le_pow_left₀ (div_nonneg hr.le hD0.le) hsumlo 2
  have hn0:(0:ℝ)<n:=by exact_mod_cast hn
  have hprod: r^2/‖P.eval 0-w‖^2≤(n:ℝ)*∑z∈S,f z^2:=by
    simpa only [div_pow] using hsq.trans hCS
  change r^2/((n:ℝ)*‖P.eval 0-w‖^2)≤∑z∈S,f z^2
  apply (div_le_iff₀ (by positivity)).mpr
  rw [div_le_iff₀ (by positivity : 0<‖P.eval 0-w‖^2)] at hprod
  nlinarith

#print axioms leading_fiber_mass
end KLR2025
