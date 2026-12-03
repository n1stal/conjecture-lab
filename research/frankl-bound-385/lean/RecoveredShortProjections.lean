import RecoveredShortEntropyRange
import RecoveredProjectionRanges
noncomputable section
open Real Set FranklMaxCert
namespace FranklRecovery.ShortIBox
open QBox IBox Scalar
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
def logB:=part (fun a=>if 0<a.lo then ShortBounds.lr a else none)
def ent:=part (fun a=>if 0≤a.lo ∧ a.hi≤1 then ShortBounds.hr a else none)
theorem slog {A:OB}{x:ℝ}(a:Sound A x):Sound (logB A) (log x):=by
  apply s_part a
  intro X h Y j
  split at j
  next hp=>exact ShortBounds.lr_sound hp h j
  next=>contradiction
theorem sent {A:OB}{x:ℝ}(a:Sound A x):Sound (ent A) (binEntropy x):=by
  apply s_part a
  intro X h Y j
  split at j
  next hp=>exact ShortBounds.hr_sound hp.1 hp.2 h j
  next=>contradiction
def phi(X:QBox):OB:=unit (root (mul (ent (v (ur X))) (inv L2)))
theorem sphi {X:QBox}{x:ℝ}(hx:X.Mem x)(h0:0≤X.lo)(h1:X.hi≤1):Sound (phi X) (ph x):=by
  have a:=sroot (smul (sent (sur hx h0 h1)) (sinv sL2))
  have x0:0≤x:=le_trans (by exact_mod_cast h0) hx.1
  have x1:x≤1:=le_trans hx.2 (by exact_mod_cast h1)
  have pp:=ph_unit x0 x1
  have e:Real.sqrt (binEntropy (u x)*(Real.log 2)⁻¹)=ph x:=by
    rw [←div_eq_mul_inv,←ph_sq x0 x1,Real.sqrt_sq pp.1]
  rw [e] at a
  exact sunit a pp.1 pp.2
def dxD (X:QBox):OB:=
  let x:=v X; let z:=sub (k 1) x; let w:=add (k 1) x
  mul z (add (mul w (logB w)) (mul z (logB z)))
theorem dx_direct {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x):Sound (dxD X) (DX x):=by
  have ⟨x0,x1⟩:=x_unit h0 h1 hx
  rw [DX_expr x0 x1]
  have s:=sv hx
  have z:=ssub (sk 1) s
  have w:=sadd (sk 1) s
  simpa [dxD,diagExpr] using smul z (sadd (smul w (slog w)) (smul z (slog z)))
def dSlope (X:QBox):OB:=
  let x:=v X; let z:=sub (k 1) x; let w:=add (k 1) x
  scale (-2) (add (mul x (logB w)) (mul z (logB z)))
theorem dx_slope {X:QBox}{x:ℝ}(hx:X.Mem x):Sound (dSlope X) (diagSlope x):=by
  have s:=sv hx
  have z:=ssub (sk 1) s;have w:=sadd (sk 1) s
  simpa [dSlope,diagSlope] using sscale (-2) (sadd (smul s (slog w)) (smul z (slog z)))

def dx (X:QBox):OB:=if interior X then
  meet (v (dxCrude X)) (meet (dxD X) (mv X (dxD (exactQ (mid X))) (dSlope X))) else v (dxCrude X)
theorem sdx {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x):Sound (dx X) (DX x):=by
  unfold dx;split
  next hi=>
    apply smeet (dx_crude h0 h1 hx)
    apply smeet (dx_direct h0 h1 hx)
    apply mvs hx (fun z hz=>DX_deriv (inner_of hi hz).1 (inner_of hi hz).2)
    · have b:=x_unit h0 h1 (mid_in hx)
      exact dx_direct (by exact_mod_cast b.1) (by exact_mod_cast b.2) (mem_exactQ _)
    · exact fun _ hz=>dx_slope hz
  next=>exact dx_crude h0 h1 hx

def wDraw (X:QBox):OB:=sub (scale qi (ent (v (ur X)))) (dx X)
theorem wdirect {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x):Sound (wDraw X) (W x):=by
  simpa [wDraw,W,qi_cast] using ssub (sscale qi (sent (sur hx h0 h1))) (sdx h0 h1 hx)
def wSl (X:QBox):OB:=
  let U:=v (ur X)
  sub (scale qi (mul (sub (logB (sub (k 1) U)) (logB U)) (urSlope X))) (dSlope X)
theorem wslope {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x):
    Sound (wSl X) (q*((log (1-u x)-log (u x))*(2*x*(1+tau*(1-x)*(1-2*x))))-diagSlope x):=by
  let s:=sur hx h0 h1
  simpa [wSl,qi_cast] using ssub (sscale qi (smul (ssub (slog (ssub (sk 1) s)) (slog s)) (uslope hx))) (dx_slope hx)
def wRaw (X:QBox):OB:=if interior X then
  meet (wDraw X) (mv X (wDraw (exactQ (mid X))) (wSl X)) else wDraw X
theorem swRaw {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x):Sound (wRaw X) (W x):=by
  unfold wRaw;split
  next hi=>
    apply smeet (wdirect h0 h1 hx)
    apply mvs hx (fun z hz=>W_deriv (inner_of hi hz).1 (inner_of hi hz).2)
    · have b:=x_unit h0 h1 (mid_in hx)
      exact wdirect (by exact_mod_cast b.1) (by exact_mod_cast b.2) (mem_exactQ _)
    · exact fun _ hz=>wslope h0 h1 hz
  next=>exact wdirect h0 h1 hx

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

#print axioms sphi
#print axioms sdx
#print axioms swRaw
#print axioms sdBox
#print axioms samp
end FranklRecovery.ShortIBox
