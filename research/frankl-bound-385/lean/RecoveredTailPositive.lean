import RecoveredProfileBounds
open Real Set
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
namespace FranklRecovery.Features
open Scalar FranklEntropy

def tailC:ℝ:=(13/2)/((1-(s0-eps)+(9/4)*z0)/(4*(167/200))+(111/40)/mu)

/-- Uniform tail contribution with the exact frozen rational parameters. -/
theorem tail_positive (X:Profile)(A:ℝ)
    (hS:|X.s-s0|≤eps)(hE:0≤X.e ∧ X.e≤z0)
    (hD:0≤X.defect ∧ X.defect≤(X.s/4+7/25*X.e)*X.e)
    (hPay:tailC*X.defect≤A+mu*Q*X.p^2):
    X.e/25000≤lam*((2*X.s-1)*X.e-X.defect)+
      mu*(Q*X.p^2-X.defect-2*(m-X.s)*X.e)+A-m*X.e:=by
  have hs:=abs_le.mp hS
  have hmu:0≤mu:=by norm_num [mu]
  have hl:0≤lam:=by norm_num [lam]
  have hsL:s0-eps≤X.s:=by linarith only [hs.1]
  have hsU:X.s≤s0+eps:=by linarith only [hs.2]
  have hLin: lam*(2*(s0-eps)-1)-2*mu*(m-(s0-eps))-m≤
      lam*(2*X.s-1)-2*mu*(m-X.s)-m:=by
    nlinarith only [mul_nonneg hl (sub_nonneg.mpr hsL),mul_nonneg hmu (sub_nonneg.mpr hsL)]
  have hLinE:=mul_le_mul_of_nonneg_right hLin hE.1
  have hDe:X.defect≤((s0+eps)/4+7/25*z0)*X.e:=
    hD.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hsU,hE.2]) hE.1)
  let K:=max 0 (lam+mu-tailC)
  have H:0≤K:=le_max_left _ _
  have H':lam+mu-tailC≤K:=le_max_right _ _
  have hD1:=mul_le_mul_of_nonneg_right H' hD.1
  have hD2:=mul_le_mul_of_nonneg_left hDe H
  have exactTail:1/25000≤lam*(2*(s0-eps)-1)-2*mu*(m-(s0-eps))-m-
      K*((s0+eps)/4+7/25*z0):=by norm_num [K,tailC,lam,mu,m,q,s0,eps,z0,max_def]
  have hT:=mul_le_mul_of_nonneg_right exactTail hE.1
  nlinarith only [hLinE,hD1,hD2,hT,hPay]

theorem tail_defect (A:Type)[Fintype A](R:Law A)(x:A→ℝ)(hx0:∀a,0≤x a)(hx1:∀a,x a≤1)
    (hd:∀y,0≤y→y≤1→DX y≤(y/4+7/25*binEntropy y)*binEntropy y):
    (actualProfile R x).defect≤((actualProfile R x).s/4+7/25*(actualProfile R x).e)*(actualProfile R x).e:=by
  have h:=defect_factor_bound R x hx0 hx1 (fun y=>y/4+7/25*binEntropy y) binEntropy
    (fun a=>add_nonneg (div_nonneg (hx0 a) (by norm_num)) (mul_nonneg (by norm_num) (binEntropy_nonneg (hx0 a) (hx1 a)))) (fun a=>binEntropy_nonneg (hx0 a) (hx1 a))
    (fun a=>hd _ (hx0 a) (hx1 a))
  have E:expect R x (fun y=>y/4+7/25*binEntropy y)=
      (actualProfile R x).s/4+7/25*(actualProfile R x).e:=by
    change (∑a,R.mass a*(x a/4+7/25*binEntropy (x a)))=
      (∑a,R.mass a*x a)/4+(7/25)*(∑a,R.mass a*binEntropy (x a))
    calc
      _=∑a,(R.mass a*x a*(4:ℝ)⁻¹+(7/25)*(R.mass a*binEntropy (x a))):=by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _=_:=by
        rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,←div_eq_mul_inv]
  rw [E] at h
  exact h

#print axioms tail_positive
#print axioms tail_defect
end FranklRecovery.Features
