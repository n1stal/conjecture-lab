import RecoveredIntervalTests
noncomputable section
open Real Set FranklMaxCert FranklEntropy
namespace FranklRecovery.Scalar
set_option linter.unusedSimpArgs false
theorem W_le_norm {x:ℝ}(hx0:0≤x)(hx1:x≤1):W x ≤ Q*(ph x)^2:=by
  rw [ph_sq hx0 hx1]
  have L:(log 2)≠0:=(log_pos (by norm_num)).ne'
  have d:=DX_nonneg hx0 hx1
  unfold W Q
  field_simp
  linarith only [d]
theorem d_bounds {x:ℝ}(x0:0≤x)(x1:x≤1)(w0:0≤W x):
  0≤d x ∧ d x≤Q*ph x ∧ d x*ph x=W x:=by
  have P:=ph_unit x0 x1
  have Wb:=W_le_norm x0 x1
  rcases P.1.eq_or_lt with z|z
  · have w:W x=0:=by rw [←z] at Wb;linarith
    simp [d,w,←z]
  · exact ⟨div_nonneg w0 z.le,(div_le_iff₀ z).mpr (by nlinarith only [Wb]),div_mul_cancel₀ _ z.ne'⟩
theorem fBase_diagonal (x:ℝ):x^2+fBase x^2=u x:=by
  rw [u_poly];unfold fBase
  have e:=Real.sq_sqrt tau_guard.nonneg
  rw [mul_pow,mul_pow,e]
  ring
theorem norm_entropy {x:ℝ}(x0:0≤x)(x1:x≤1):
    sqrt (binEntropy (u x)/log 2)=ph x:=by
  rw [←ph_sq x0 x1,sqrt_sq (ph_unit x0 x1).1]
inductive Regime where | base | linear | calibrated | arc deriving DecidableEq, Repr
def regime(x:ℝ):Regime:=if 57/100≤x ∧ x≤139/200 then .arc else
  if 2/5≤x ∧ x≤1/2 then .linear else if 1/2<x ∧ x≤67/100 then .calibrated else .base

def regResponse:Regime→ℝ→ℝ
  | .base,x=>fBase x
  | .linear,x=>x
  | .calibrated,x=>fCircle x
  | .arc,x=>fCircle x
def optLin (x:ℝ):ℝ:=sqrt (binEntropy (2*x^2)/log 2)
def calB (x r:ℝ):ℝ:=sqrt (W x+2*Q*ph x*((58/100)*max 0 (r-ph x)))
def regAmp:Regime→ℝ→ℝ
  | .base,x=>sqrt (W x)
  | .linear,x=>calB x (optLin x)
  | .calibrated,x=>calB x 1
  | .arc,x=>sqrt (Q-DX x)
def regK:Regime→ℝ→ℝ
  | .base,x=>(x*(1-x))*(1-tau*(x*(1-x)))
  | .linear,x=>x*(1-2*x)
  | .calibrated,x=>x-1/2
  | .arc,x=>x-1/2
theorem reg_response (x:ℝ):regResponse (regime x) x=fArc x:=by
  unfold regime fArc fCal
  by_cases a:57/100≤x ∧ x≤139/200
  · simp only [ite_eq_left a,regResponse]
  simp only [ite_eq_right a]
  by_cases b:2/5≤x ∧ x≤1/2
  · simp only [ite_eq_left b,regResponse]
  simp only [ite_eq_right b]
  split <;> rfl
theorem circle_diag {x:ℝ}(hx:0≤x)(hx':x≤139/200):x^2+fCircle x^2=1/2:=by
  have b:x^2≤1/2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (show 0≤139/200+x by linarith)]
  unfold fCircle
  rw [sq_sqrt (sub_nonneg.mpr b)];ring
theorem reg_amp {x:ℝ}(x0:0≤x)(x1:x≤1):regAmp (regime x) x=amp x:=by
  unfold regime amp
  by_cases a:57/100≤x ∧ x≤139/200
  · simp only [ite_eq_left a,regAmp]
  rw [ite_eq_right a,ite_eq_right a]
  by_cases b:2/5≤x ∧ x≤1/2
  · simp only [ite_eq_left b,regAmp,calB,bump,fCal,optLin,show x^2+x^2=2*x^2 by ring]
  rw [ite_eq_right b]
  by_cases c:1/2<x ∧ x≤67/100
  · have e:=circle_diag x0 (show x≤139/200 by linarith [c.2])
    have L:log 2≠0:=(log_pos (by norm_num)).ne'
    have hh:binEntropy (1/2)=log 2:=by simpa only [one_div] using binEntropy_two_inv
    simp only [ite_eq_right b,ite_eq_left c,regAmp,calB,bump,fCal,e,hh,div_self L,sqrt_one]
  · simp only [ite_eq_right b,ite_eq_right c,regAmp,bump,fCal,fBase_diagonal,norm_entropy x0 x1,sub_self,max_self,mul_zero,add_zero]

theorem reg_k {x:ℝ}(x0:0≤x):regK (regime x) x=kArc x:=by
  unfold kArc
  rw [←reg_response]
  unfold regime
  split
  next h=>
    have D:=circle_diag x0 h.2
    simp only [regK,regResponse]
    linarith
  next _=>
    split
    next=>simp only [regK,regResponse];ring
    next _=>
      split
      next h=>
        have D:=circle_diag x0 (show x≤139/200 by linarith [h.2])
        simp only [regK,regResponse]
        linarith
      next _=>
        simp only [regK,regResponse,fBase]
        rw [mul_pow,Real.sq_sqrt tau_guard.nonneg]
        ring

#print axioms d_bounds
#print axioms reg_amp
#print axioms reg_k
end FranklRecovery.Scalar
namespace FranklRecovery.IBox
open QBox Scalar
set_option linter.unusedSimpArgs false
def upper (A:OB):OB:=unary (fun a=>⟨0,a.hi⟩) A
theorem supper {A:OB}{x y:ℝ}(ha:Sound A y)(x0:0≤x)(xy:x≤y):Sound (upper A) x:=
  s_unary ha _ (fun _ h=>⟨by simpa using x0,xy.trans h.2⟩)
def qLog:OB:=scale qi L2
theorem sqLog:Sound qLog Q:=by simpa [qLog,Scalar.Q,qi_cast] using sscale qi sL2
def dBox (X:QBox):OB:=
  let cap:=upper (mul qLog (phi X))
  match phi X with
  | some p => if 0<p.lo then meet cap (mul (wRaw X) (inv (v p))) else cap
  | none=>none
theorem sdBox {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)(w0:0≤W x):
    Sound (dBox X) (d x):=by
  have R:=x_unit h0 h1 hx
  have C:=d_bounds R.1 R.2 w0
  have P:=sphi hx h0 h1
  have B:=supper (smul sqLog P) C.1 C.2.1
  unfold dBox;split
  next p hp=>
    split
    next=>
      apply smeet B
      simpa [d,div_eq_mul_inv] using smul (swRaw h0 h1 hx) (sinv (sv (P _ hp)))
    next=>exact B
  next=>intro Y h;contradiction
def ampOpt (X:QBox)(r:OB):OB:=root (add (wRaw X) (mul (mul (scale 2 qLog) (phi X))
    (scale (58/100) (nn (sub r (phi X))))))
theorem opt_sound {X:QBox}{x z:ℝ}{R:OB}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)(r:Sound R z):
    Sound (ampOpt X R) (calB x z):=by
  let p:=sphi hx h0 h1
  simpa only [ampOpt,calB,Rat.cast_div,Rat.cast_ofNat] using sroot (sadd (swRaw h0 h1 hx)
    (smul (smul (sscale 2 sqLog) p) (sscale (58/100) (snn (ssub r p)))))
def ampBox (X:QBox):Regime→OB
  | .base=>root (wRaw X)
  | .linear=>ampOpt X (root (mul (ent (unit (scale 2 (sq (v X))))) (inv L2)))
  | .calibrated=>ampOpt X (k 1)
  | .arc=>root (sub qLog (dx X))
theorem samp {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x):
    Sound (ampBox X (regime x)) (amp x):=by
  have ⟨x0,x1⟩:=x_unit h0 h1 hx
  rw [←reg_amp x0 x1]
  cases e:regime x with
  | base=>exact sroot (swRaw h0 h1 hx)
  | calibrated=>simpa [ampBox,regAmp] using opt_sound h0 h1 hx (sk 1)
  | arc=>exact sroot (ssub sqLog (sdx h0 h1 hx))
  | linear=>
    have rr:x≤1/2:=by
      unfold regime at e
      split at e
      next=>contradiction
      next=>
        split at e
        next h=>exact h.2
        next=>split at e <;> contradiction
    have t:=sscale 2 (ssq (sv hx))
    have b:2*x^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr rr) (show 0≤1/2+x by linarith)]
    have p:=sroot (smul (sent (sunit (by simpa using t) (by positivity) b)) (sinv sL2))
    simpa [ampBox,regAmp,optLin,div_eq_mul_inv] using opt_sound h0 h1 hx p
def kb (X:QBox):Regime→OB
  | .base=>let xy:=mul (v X) (sub (k 1) (v X));mul xy (sub (k 1) (scale ti xy))
  | .linear=>mul (v X) (sub (k 1) (scale 2 (v X)))
  | .calibrated=>sub (v X) (k (1/2))
  | .arc=>sub (v X) (k (1/2))
theorem skb {X:QBox}{x:ℝ}(hx:X.Mem x)(x0:0≤x):
    Sound (kb X (regime x)) (kArc x):=by
  rw [←reg_k x0]
  cases regime x with
  | base=>
    let xy:=smul (sv hx) (ssub (sk 1) (sv hx))
    simpa [kb,regK,ti_cast] using smul xy (ssub (sk 1) (sscale ti xy))
  | linear=>simpa [kb,regK] using smul (sv hx) (ssub (sk 1) (sscale 2 (sv hx)))
  | arc=>simpa [kb,regK] using ssub (sv hx) (sk (1/2))
  | calibrated=>simpa [kb,regK] using ssub (sv hx) (sk (1/2))
#print axioms sdBox
#print axioms samp
#print axioms skb
end FranklRecovery.IBox
