import FranklMaxPsiConcave
open FranklEntropy
namespace FranklMaxCert.Adaptive
open Reveal Psi
set_option maxHeartbeats 2100000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

/-- Crude polynomial-exponential logit inequality. The only certificate is
degree five with integer Bernstein coefficients on [0,1] and [1,2]. -/
theorem quartic_gain {v:ℝ}(v0:0≤v):v^2+2*v≤1+Real.exp v:=by
  have h:=Real.sum_le_exp_of_nonneg v0 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  let P:ℝ→ℝ:=fun u=>240-120*u-60*u^2+20*u^3+5*u^4+u^5
  have pf:0≤P v:=by
    by_cases v1:v≤1
    · have w:0≤1-v:=sub_nonneg.mpr v1
      calc
       0≤240*(1-v)^5+5*216*v*(1-v)^4+10*186*v^2*(1-v)^3+
         10*152*v^3*(1-v)^2+5*117*v^4*(1-v)+86*v^5:=by positivity
       _=P v:=by unfold P;ring
    by_cases v2:v≤2
    · let w:=v-1
      have w0:0≤w:=by dsimp [w];linarith
      have w1:0≤1-w:=by dsimp [w];linarith
      calc
       0≤86*(1-w)^5+5*55*w*(1-w)^4+10*28*w^2*(1-w)^3+
          10*10*w^3*(1-w)^2+5*8*w^4*(1-w)+32*w^5:=by positivity
       _=P v:=by unfold P w;ring
    · let w:=v-2
      have w0:0≤w:=by dsimp [w];linarith
      calc
       0≤32+120*w+260*w^2+100*w^3+15*w^4+w^5:=by positivity
       _=P v:=by unfold P w;ring
  dsimp [P] at pf
  nlinarith only [pf,h]

theorem slope_low {z:ℝ}(z0:0<z)(zlo:z≤1/2):0≤slp z:=by
  unfold slp;exact sub_nonneg.mpr (Real.log_le_log z0 (by linarith))
theorem slope_high {z:ℝ}(zlo:1/2≤z)(z1:z<1):slp z≤0:=by
  unfold slp;exact sub_nonpos.mpr (Real.log_le_log (by linarith) (by linarith))

theorem logit_bound {z:ℝ}(z0:0<z)(z1:z<1)(l0:0≤slp z):
    z*(2*slp z+(slp z)^2)≤1:=by
  have hm:0<1-z:=by linarith
  have hh:=quartic_gain l0
  have he:Real.exp (slp z)=(1-z)/z:=by
    unfold slp;rw [Real.exp_sub,Real.exp_log hm, Real.exp_log z0]
  rw [he] at hh
  have hb:=mul_le_mul_of_nonneg_right hh z0.le
  have ht:((1-z)/z)*z=1-z:=div_mul_cancel₀ _ z0.ne'
  nlinarith only [hb,ht]

/-- Costa--Sadhu's entropy curvature bound in a denominator-free form, proved
independently via a degree-5 lower Taylor polynomial for the exponential. -/
theorem entropy_log_curvature {z:ℝ}(z0:0<z)(half:z≤1/2):
    Real.binEntropy z*slp z ≤ Real.binEntropy z+z*(1-z)*(slp z)^2:=by
  have z1:z<1:=by linarith
  have hmpos:0<1-z:=by linarith
  let L:=slp z;let M:= -Real.log (1-z);let U:=Real.binEntropy z
  have hl:0≤L:=slope_low z0 half
  have hz:z≤M:=by dsimp [M];linarith only [Real.log_le_sub_one_of_pos hmpos]
  have inv:=Real.log_le_sub_one_of_pos (inv_pos.mpr hmpos)
  rw [Real.log_inv] at inv
  have hi:((1-z)⁻¹-1)*(1-z)=z:=by field_simp [hmpos.ne'];ring
  have hmup:M*(1-z)≤z:=(mul_le_mul_of_nonneg_right inv hmpos.le).trans_eq hi
  have hM:M-z≤2*z^2:=by
    have hu:(M-z)*(1-z)≤z^2:=by nlinarith only [hmup]
    nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hz) (show 0≤1/2-z by linarith)]
  have ht:U-z*L=M:=tangent_identity z0 z1
  have hlog:z*(2*L+L^2)≤1:=logit_bound z0 z1 hl
  have hE:(M-z)*L+z^2*L^2≤M:=by
    nlinarith only [mul_le_mul_of_nonneg_right hM hl,mul_le_mul_of_nonneg_left hlog z0.le,hz]
  change U*L≤U+z*(1-z)*L^2
  have hh:=congrArg (fun v:ℝ=>v*L) ht
  change (U-z*L)*L=M*L at hh
  nlinarith only [hE,ht,hh]

noncomputable def lamD (z:ℝ):ℝ:=slp z/Real.binEntropy z
noncomputable def lamDD (z:ℝ):ℝ:=
    (-(1/(z*(1-z)))*Real.binEntropy z-(slp z)^2)/(Real.binEntropy z)^2
noncomputable def moment (z:ℝ):ℝ:=z*lamD z

theorem dlamD {z:ℝ}(z0:0<z)(z1:z<1):
    HasDerivAt lamD (lamDD z) z:=by
  convert (slp_deriv z0 z1).div (hder z0 z1) (Real.binEntropy_pos z0 z1).ne' using 1 <;> first | rfl | simp [lamDD,pow_two]

theorem lamDD_nonpos {z:ℝ}(z0:0<z)(z1:z<1):lamDD z≤0:=by
  unfold lamDD
  have H:=Real.binEntropy_nonneg z0.le z1.le
  have w:0<z*(1-z):=mul_pos z0 (sub_pos.mpr z1)
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (one_div_nonneg.mpr w.le)) H).trans (sq_nonneg _))) (sq_nonneg _)

theorem low_log_deriv_bound {z:ℝ}(z0:0<z)(half:z≤1/2):
    lamDD z+lamD z/(z*(1-z))≤0:=by
  have z1:z<1:=by linarith
  have hH:=Real.binEntropy_pos z0 z1
  have w:0<z*(1-z):=mul_pos z0 (sub_pos.mpr z1)
  have he:(lamDD z+lamD z/(z*(1-z)))*(z*(1-z)*(Real.binEntropy z)^2)=
    -Real.binEntropy z-z*(1-z)*(slp z)^2+Real.binEntropy z*slp z:=by
    unfold lamDD lamD;field_simp [z0.ne',(sub_pos.mpr z1).ne',hH.ne'] <;> ring
  have hn:=entropy_log_curvature z0 half
  by_contra hh
  have hP:=mul_pos (lt_of_not_ge hh) (mul_pos w (sq_pos_of_pos hH))
  linarith only [he,hP,hn]

theorem dMoment {z:ℝ}(z0:0<z)(z1:z<1):HasDerivAt moment (lamD z+z*lamDD z) z:=by
  convert (hasDerivAt_id z).mul (dlamD z0 z1) using 1 <;> first | rfl | simp [moment]
theorem dMoment_nonpos {z:ℝ}(z0:0<z)(z1:z<1):lamD z+z*lamDD z≤0:=by
  by_cases hz:z≤1/2
  · have hL:0≤lamD z:=div_nonneg (slope_low z0 hz) (Real.binEntropy_nonneg z0.le z1.le)
    have h:=low_log_deriv_bound z0 hz
    have w:0<z*(1-z):=mul_pos z0 (sub_pos.mpr z1)
    have hw:(lamDD z+lamD z/(z*(1-z)))*(z*(1-z))=lamDD z*(z*(1-z))+lamD z:=by
      rw [add_mul,div_mul_cancel₀ _ w.ne']
    have h1:=mul_nonpos_of_nonpos_of_nonneg h w.le
    have hn:=lamDD_nonpos z0 z1
    nlinarith only [hw,h1,mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg z)]
  · have hl:lamD z≤0:=div_nonpos_of_nonpos_of_nonneg (slope_high (by linarith) z1) (Real.binEntropy_nonneg z0.le z1.le)
    exact add_nonpos hl (mul_nonpos_of_nonneg_of_nonpos z0.le (lamDD_nonpos z0 z1))

#print axioms low_log_deriv_bound
#print axioms dMoment_nonpos
end FranklMaxCert.Adaptive
