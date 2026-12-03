import RecoveredPlaneData
import RecoveredTailPositive
import RecoveredActualTailPayment
noncomputable section
open Real Set FranklEntropy
open scoped BigOperators
namespace FranklRecovery.OneSided
open Features Scalar NativeTail
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000

/-- Only an upper bound on the actual frozen dual price, not near-regularity
of the family, is needed to pay positive excess in the absence marginal. -/
theorem raw_mean_prices :∀j:Fin 24,∀i:Fin 23,(planesData j i).mean≤(2:ℚ):=by decide +kernel
theorem mean_prices (j:Fin 24)(i:Fin 23):(planesData j i).toReal.mean≤(2:ℝ):=by
  change ((planesData j i).mean:ℝ)≤2
  exact_mod_cast raw_mean_prices j i

theorem plane_sound_onesided (P:Plane)(c:Endpoint)(X:Profile)
    (hρ:0≤P.rho ∧ P.rho≤mu)(hlw:0≤c.lw)
    (ha:P.a≤X.p)(hb:X.p≤P.b)(he:z0≤X.e)(he1:X.e≤1)(he0:0≤X.e)
    (hkap:0≤P.kap)(hlo:0≤P.low)(hhi:0≤P.high)
    (hQlo:0≤Qlo ∧ Qlo≤Q)(hQhi:Q≤Qhi)
    (hD:X.defect≤Qhi*((P.a+P.b)*X.p-P.a*P.b)-P.a*X.d)
    (hs:s0-eps≤X.s)(hmn:|P.mean|≤100)(hprice:P.mean≤2):
    P.value c X-1/1000000≤c.score X:=by
  by_cases E:X.s≤s0
  · apply plane_sound P c X hρ hlw ha hb he he1 he0 hkap hlo hhi hQlo hQhi hD _ hmn
    rw [abs_le]
    have e:0≤eps:=by norm_num [eps]
    exact ⟨by linarith only [hs],by linarith only [e,E]⟩
  let X0:Profile:={X with s:=s0}
  have heq:|X0.s-s0|≤eps:=by simp [X0,eps]
  have h:=plane_sound P c X0 hρ hlw ha hb he he1 he0 hkap hlo hhi hQlo hQhi hD heq hmn
  have Pid:P.value c X=P.value c X0+P.mean*(X.s-s0):=by
    rw [plane_expansion,plane_expansion];simp only [X0];ring
  have Sid:c.score X=c.score X0+2*(lam+mu)*(X.s-s0)*X.e:=by
    unfold Endpoint.score Profile.base;simp only [X0];ring
  have rate:2≤2*(lam+mu)*z0:=by norm_num [lam,mu,z0]
  have slope:=hprice.trans (rate.trans (mul_le_mul_of_nonneg_left he (by norm_num [lam,mu])))
  have pay:=mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr (le_of_not_ge E))
  rw [Pid,Sid]
  nlinarith only [h,pay]

/-- The low-entropy ledger also improves monotonically with the absence
marginal, including the s/4 term in the diagonal bound. -/
theorem tail_positive_onesided (X:Profile)(A:ℝ)
    (hs:s0-eps≤X.s)(hE:0≤X.e ∧ X.e≤z0)
    (hD:0≤X.defect ∧ X.defect≤(X.s/4+7/25*X.e)*X.e)
    (hPay:tailC*X.defect≤A+mu*Q*X.p^2):
    X.e/25000≤lam*((2*X.s-1)*X.e-X.defect)+
      mu*(Q*X.p^2-X.defect-2*(m-X.s)*X.e)+A-m*X.e:=by
  let K:=max 0 (lam+mu-tailC)
  have K0:0≤K:=le_max_left _ _
  have Kl:lam+mu-tailC≤K:=le_max_right _ _
  have d:=hD.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hE.2] :
      X.s/4+7/25*X.e≤X.s/4+7/25*z0) hE.1)
  have dc: (lam+mu-tailC)*X.defect≤K*((X.s/4+7/25*z0)*X.e):=
    (mul_le_mul_of_nonneg_right Kl hD.1).trans (mul_le_mul_of_nonneg_left d K0)
  have slope:0≤2*(lam+mu)-K/4:=by norm_num [K,tailC,lam,mu,s0,eps,z0,max_def]
  have cert:1/25000≤lam*(2*(s0-eps)-1)-2*mu*(m-(s0-eps))-m-
      K*((s0-eps)/4+7/25*z0):=by norm_num [K,tailC,lam,mu,m,q,s0,eps,z0,max_def]
  have pay:(1/25000:ℝ)≤lam*(2*X.s-1)-2*mu*(m-X.s)-m-K*(X.s/4+7/25*z0):=by
    nlinarith only [cert,mul_nonneg (sub_nonneg.mpr hs) slope]
  have h:=mul_le_mul_of_nonneg_right pay hE.1
  nlinarith only [h,dc,hPay]

theorem income_mono {s:ℝ}(hs:s0-eps≤s)(s1:s≤1):tailC ≤ incomeCoeff s:=by
  have p:0<(1-s+9/4*z0)/(4*(167/200))+(111/40)/mu:=by
    have a:0≤1-s:=sub_nonneg.mpr s1
    have b:0<(9/4:ℝ)*z0:=by norm_num [z0]
    have hμ:0<mu:=by norm_num [mu]
    positivity
  unfold tailC incomeCoeff
  refine div_le_div_of_nonneg_left (by norm_num) p ?_
  apply add_le_add_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith only [hs]

#print axioms mean_prices
#print axioms plane_sound_onesided
#print axioms tail_positive_onesided
#print axioms income_mono
end FranklRecovery.OneSided
