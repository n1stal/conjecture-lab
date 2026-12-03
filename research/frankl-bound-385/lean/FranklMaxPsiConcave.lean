import FranklMaxPsiShape
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace FranklMaxCert.Psi

open Reveal
set_option maxHeartbeats 2900000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

noncomputable def psipp (t x:ℝ):ℝ:=
  let z:=g t x; let p:=gp t x; let q:=gpp t x
  (((-(1/(z*(1-z)))*p*p+slp z*q))*(2*psi t x)-(slp z*p)*(2*psip t x))/(2*psi t x)^2

theorem dpsi {t x:ℝ}(t0:0≤t)(t1:t≤1)(x0:0<x)(x1:x<1):
    HasDerivAt (psi t) (psip t x) x:=by
  obtain ⟨z0,z1,_⟩:=g_bounds t0 t1 x0 x1
  have h:HasDerivAt (fun u=>Real.binEntropy (g t u)) (slp (g t x)*gp t x) x:=
    (hder z0 z1).comp x (dg t x)
  exact h.sqrt (Real.binEntropy_pos z0 z1).ne'

theorem dpsip {t x:ℝ}(t0:0≤t)(t1:t≤1)(x0:0<x)(x1:x<1):
    HasDerivAt (psip t) (psipp t x) x:=by
  obtain ⟨z0,z1,_⟩:=g_bounds t0 t1 x0 x1
  have ws:0<psi t x:=Real.sqrt_pos.mpr (Real.binEntropy_pos z0 z1)
  have l:HasDerivAt (fun u=>slp (g t u)) (-(1/(g t x*(1-g t x)))*gp t x) x:=
    (slp_deriv z0 z1).comp x (dg t x)
  exact (l.mul (dgp t x)).div ((dpsi t0 t1 x0 x1).const_mul 2)
    (mul_ne_zero (by norm_num) ws.ne')

theorem quotient_sign {z p q U L W:ℝ}(z0:0<z)(z1:z<1)(W0:0<W)(hW:W^2=U)
    (hK:2*U*(z*(1-z)*L*q-p^2)-z*(1-z)*(L*p)^2≤0):
    ((-(1/(z*(1-z)))*p*p+L*q)*(2*W)-(L*p)*(2*(L*p/(2*W))))/(2*W)^2≤0:=by
  have hz:0<1-z:=sub_pos.mpr z1
  have dpos:0<W*z*(1-z):=mul_pos (mul_pos W0 z0) hz
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have he:((-(1/(z*(1-z)))*p*p+L*q)*(2*W)-(L*p)*(2*(L*p/(2*W))))*(W*z*(1-z))=
      2*U*(z*(1-z)*L*q-p^2)-z*(1-z)*(L*p)^2:=by
    rw [←hW];field_simp [z0.ne', hz.ne',W0.ne'];ring
  by_contra h
  have hp:=mul_pos (lt_of_not_ge h) dpos
  exact (not_lt_of_ge (he.trans_le hK)) hp

theorem psipp_nonpos {t x:ℝ}(t0:0≤t)(t1:t≤1)(x0:0<x)(x1:x<1):psipp t x≤0:=by
  obtain ⟨z0,z1,_⟩:=g_bounds t0 t1 x0 x1
  apply quotient_sign z0 z1 (Real.sqrt_pos.mpr (Real.binEntropy_pos z0 z1))
    (Real.sq_sqrt (Real.binEntropy_nonneg z0.le z1.le))
  exact curvature_sign t0 t1 x0 x1

/-- Concavity of the dependent entropy moment, uniformly for the entire
interval of amplitudes, not just the seven parameters used by the checker. -/
theorem psi_concave {t:ℝ}(t0:0≤t)(t1:t≤1):ConcaveOn ℝ (Set.Icc 0 1) (psi t):=by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=psip t) (f'':=psipp t) (convex_Icc ..)
  · unfold psi g;fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    exact (dpsi t0 t1 hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (dpsip t0 t1 hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact psipp_nonpos t0 t1 hx.1 hx.2
#print axioms psi_concave
end FranklMaxCert.Psi
