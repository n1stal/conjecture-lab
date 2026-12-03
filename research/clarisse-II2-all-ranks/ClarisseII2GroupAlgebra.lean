module
public import ClarisseII2Scalar

@[expose] public section
open Finset Matrix Complex
open scoped BigOperators
namespace ClarisseII2All
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

/-- Exact two-group obstruction. Here p,q are the two filter-amplitude
products divided by √lambda, and S is the sum of the filter weights. -/
theorem two_group_impossible (k u v a c p q S:ℝ)
    (hku:k=u+v-1)(hu:2≤u)(hv:2≤v)(ha:0<a)(hc:0<c)
    (hp:0<p)(hq:0<q)(hS:S=u*a+v*c)(hne:a≠c)
    (h5:p*(v*q-(v-1)*p)=a*(k*S-a))
    (h6:q*(u*p-(u-1)*q)=c*(k*S-c))
    (hmoment:(p-q)^2=(a-c)^2):False:=by
  have hk:3≤k:=by linarith
  have up:0<u:=by linarith
  have vp:0<v:=by linarith
  have kp:0<k:=by linarith
  have Sp:0<S:=by rw [hS];positivity
  have u1:0<u-1:=by linarith
  have v1:0<v-1:=by linarith
  have bp:0<(u-1)*q+(v-1)*p:=add_pos (mul_pos u1 hq) (mul_pos v1 hp)
  have ku:0<k*u-1:=by
    have e:=mul_le_mul_of_nonneg_right hk up.le
    nlinarith only [e,hu]
  have kv:0<k*v-1:=by
    have e:=mul_le_mul_of_nonneg_right hk vp.le
    nlinarith only [e,hv]
  have cp:0<k*S-a-c:=by
    rw [hS,show k*(u*a+v*c)-a-c=(k*u-1)*a+(k*v-1)*c by ring]
    positivity
  have h8:(p-q)*((u-1)*q+(v-1)*p)+(a-c)*(k*S-a-c)=0:=by
    linear_combination -h5+h6
  have factor:(p-q-(a-c))*(p-q+(a-c))=0:=by
    linear_combination hmoment
  rcases mul_eq_zero.mp factor with h|h
  · have e:p-q=a-c:=sub_eq_zero.mp h
    rw [e] at h8
    have eq:(a-c)*(((u-1)*q+(v-1)*p)+(k*S-a-c))=0:=by linear_combination h8
    have z:((u-1)*q+(v-1)*p)+(k*S-a-c)=0:=
      (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hne)
    linarith
  · have dr:p-q=-(a-c):=by linarith
    rw [dr] at h8
    have eq:(a-c)*(((u-1)*q+(v-1)*p)-(k*S-a-c))=0:=by linear_combination -h8
    have z:((u-1)*q+(v-1)*p)-(k*S-a-c)=0:=
      (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hne)
    have pe:p=q-(a-c):=by linarith
    have e1:(k-1)*q=k*S-a-c+(v-1)*(a-c):=by
      rw [pe] at z
      linear_combination z+q*hku
    have e2:k*S-a-c+(v-1)*(a-c)=(k-1)*(S+a):=by
      linear_combination hS-a*hku
    rw [e2] at e1
    have qEq:q=S+a:=mul_left_cancel₀ (show k-1≠0 by linarith) e1
    have pEq:p=S+c:=by linarith
    rw [qEq,pEq] at h6
    have inEq:u*(S+c)-(u-1)*(S+a)=a+(k+1)*c:=by
      linear_combination hS-c*hku
    rw [inEq] at h6
    have impossible:0<(S+a)*(a+(k+1)*c)-c*(k*S-c):=by
      have eq:(S+a)*(a+(k+1)*c)-c*(k*S-c)=S*a+S*c+a^2+a*(k+1)*c+c^2:=by ring
      rw [eq]
      positivity
    linarith

/-- Unscaled form used by the actual witness optimization. -/
theorem two_group_unscaled_impossible (k u v a c p q S lam:ℝ)
    (hku:k=u+v-1)(hu:2≤u)(hv:2≤v)(ha:0<a)(hc:0<c)
    (hp:0<p)(hq:0<q)(hl:0<lam)(hS:S=u*a+v*c)(hne:a≠c)
    (h5:p*(v*q-(v-1)*p)=lam*a*(k*S-a))
    (h6:q*(u*p-(u-1)*q)=lam*c*(k*S-c))
    (hmoment:(p-q)^2=lam*(a-c)^2):False:=by
  let r:=Real.sqrt lam
  have rp:0<r:=Real.sqrt_pos_of_pos hl
  have rs:r^2=lam:=Real.sq_sqrt hl.le
  apply two_group_impossible k u v a c (p/r) (q/r) S hku hu hv ha hc
    (div_pos hp rp) (div_pos hq rp) hS hne
  · field_simp [rp.ne']
    linear_combination h5-a*(k*S-a)*rs
  · field_simp [rp.ne']
    linear_combination h6-c*(k*S-c)*rs
  · field_simp [rp.ne']
    linear_combination hmoment-(a-c)^2*rs

#print axioms two_group_impossible
#print axioms two_group_unscaled_impossible
end
end ClarisseII2All
