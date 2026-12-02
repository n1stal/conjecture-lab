module
public import MomentRootMean

@[expose] public section
open Polynomial Real Finset
namespace WangMomentSharp

theorem cosh_log_formula (r:ℝ)(hr:0<r) :
    Real.cosh (Real.log r)=(r+r⁻¹)/2 := by
  rw [Real.cosh_eq, Real.exp_log hr, Real.exp_neg,Real.exp_log hr]

theorem cosh_nat_log_bound (r:ℝ)(hr:1≤r)(n:ℕ) :
    Real.cosh ((n:ℝ)*Real.log r)≤r^n := by
  have hr0:0<r:=by linarith
  rw [Real.cosh_eq,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hr0]
  have hp:1≤r^n:=one_le_pow₀ hr
  have hpi:(r^n)⁻¹≤1:=inv_le_one_of_one_le₀ hp
  linarith

/-- Exact finite lower bound with a free parameter r>1. For a polynomial
prefactor K, its normalized error log(K)/n tends to zero. Then the leading
coefficient on n tends to 1/2 as r tends to infinity. -/
theorem root_mean_rate (n:ℕ)(z:Fin n→ℝ)(hz0:∀i,0≤z i)(hz1:∀i,z i≤1)
    (p:ℝ[X])(hp:p=(∏ i : Fin n, (X-C (z i))))
    (K:ℝ)(hK:0<K)(hd:p.natDegree≤n)
    (hb:∀ x∈Set.Icc 0 1, |p.eval x|≤K*(1/4:ℝ)^n)
    (r:ℝ)(hr:1<r) :
    ((r-1)^2/(4*r))*((2*(n:ℝ)/(r+1))-Real.log K)≤∑ i:Fin n,z i := by
  have hr0:0<r:=by linarith
  let R:ℝ:=(1+Real.cosh (Real.log r))/2
  have hR:R=(r+2+r⁻¹)/4:=by dsimp[R];rw [cosh_log_formula r hr0];ring
  have hR1:R-1=(r-1)^2/(4*r):=by rw [hR];field_simp;ring
  have hRp:1<R:=by have h:=div_pos (sq_pos_of_pos (sub_pos.mpr hr)) (show 0<4*r by positivity);linarith
  have hcosh:1≤Real.cosh (Real.log r):=by dsimp[R] at hRp;linarith
  have hM:0<K*(1/4:ℝ)^n:=by positivity
  have hout:=normalized_cheb_outside p n (Real.log r) _ hcosh hM hd hb
  change p.eval R≤K*(1/4:ℝ)^n*Real.cosh ((n:ℝ)*Real.log r) at hout
  have hbound:p.eval R≤K*(r/4)^n:=by
    have hh:=mul_le_mul_of_nonneg_left (cosh_nat_log_bound r hr.le n) hM.le
    have hm:K*(1/4:ℝ)^n*r^n=K*(r/4)^n:=by rw [mul_assoc,←mul_pow];congr 2;ring
    rw [hm] at hh
    exact hout.trans hh
  rw [hp,eval_prod] at hbound
  simp only [eval_sub,eval_X,eval_C] at hbound
  have hmain:=root_sum_log_bound n z hz0 hz1 R (K*(r/4)^n) hRp (by positivity) hbound
  have hRratio:R/(r/4)=(1+r⁻¹)^2:=by rw [hR];field_simp;ring
  have hlog:Real.log R-Real.log (r/4)=2*Real.log (1+r⁻¹):=by
    rw [←Real.log_div (by linarith : R≠0) (div_ne_zero hr0.ne' (by norm_num)),
      hRratio,Real.log_pow]
    norm_num
  have hl:1/(r+1)≤Real.log (1+r⁻¹):=by
    have h:=Real.one_sub_inv_le_log_of_pos (show 0<1+r⁻¹ by positivity)
    have hh:1-(1+r⁻¹)⁻¹=1/(r+1):=by field_simp;ring
    rwa [hh] at h
  rw [Real.log_mul hK.ne' (pow_ne_zero _ (div_ne_zero hr0.ne' (by norm_num))),
    Real.log_pow] at hmain
  have hinner:2*(n:ℝ)/(r+1)-Real.log K≤
      (n:ℝ)*Real.log R-(Real.log K+(n:ℝ)*Real.log (r/4)):=by
    have hh:=mul_le_mul_of_nonneg_left hl (show 0≤2*(n:ℝ) by positivity)
    simp only [div_eq_mul_inv, one_mul] at hh hlog ⊢
    nlinarith only [hh, congrArg (fun x:ℝ=>(n:ℝ)*x) hlog]
  have hprod:=mul_le_mul_of_nonneg_left hinner (show 0≤R-1 by linarith)
  rw [hR1] at hprod hmain
  exact hprod.trans hmain

#print axioms root_mean_rate
end WangMomentSharp
