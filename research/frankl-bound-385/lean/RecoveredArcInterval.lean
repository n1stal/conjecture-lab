import RecoveredArcGeometry
noncomputable section
open Real Set FranklMaxCert FranklEntropy
namespace FranklRecovery.ArcBox
open Scalar IBox QBox
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

def fbox (X:QBox):Regime→OB
  | .base=>IBox.mul (IBox.mul (v X) (sub (k 1) (v X))) (root (k ti))
  | .linear=>v X
  | .calibrated|.arc=>root (sub (k (1/2)) (sq (v X)))
theorem sfbox {X:QBox}{x:ℝ}(h:X.Mem x):Sound (fbox X (regime x)) (fArc x):=by
  rw [←reg_response x]
  cases regime x with
  | linear=>exact sv h
  | base=>simpa [fbox,regResponse,fBase,ti_cast] using smul (smul (sv h) (ssub (sk 1) (sv h))) (sroot (sk ti))
  | arc=>simpa [fbox,regResponse,fCircle] using sroot (ssub (sk (1/2)) (ssq (sv h)))
  | calibrated=>simpa [fbox,regResponse,fCircle] using sroot (ssub (sk (1/2)) (ssq (sv h)))

def pbox (X:QBox):Regime→OB
  | .base=>v (ur X)
  | .linear=>scale 2 (sq (v X))
  | .calibrated|.arc=>k (1/2)
theorem spbox {X:QBox}{x:ℝ}(hx:X.Mem x)(h0:0≤X.lo)(h1:X.hi≤1):
  Sound (pbox X (regime x)) (x^2+fArc x^2):=by
  rw [physical_diag (x_unit h0 h1 hx).1]
  cases regime x with
  | base=>exact sur hx h0 h1
  | linear=>simpa [pbox,patSq] using sscale 2 (ssq (sv hx))
  | arc=>simpa [pbox,patSq] using sk (1/2)
  | calibrated=>simpa [pbox,patSq] using sk (1/2)

def normBase (X:QBox):OB:=scale qi (ent (v (ur X)))
def normOpt (X:QBox)(r:OB):OB:=add (normBase X) (IBox.mul (IBox.mul (scale 2 qLog) (phi X))
    (scale (58/100) (nn (sub r (phi X)))))
def nbox (X:QBox):Regime→OB
  | .base=>normBase X
  | .linear=>normOpt X (root (IBox.mul (ent (unit (scale 2 (sq (v X))))) (inv L2)))
  | .calibrated=>normOpt X (k 1)
  | .arc=>qLog
theorem snormBase {X:QBox}{x:ℝ}(hx:X.Mem x)(h0:0≤X.lo)(h1:X.hi≤1):
  Sound (normBase X) (q*binEntropy (u x)):=by
  simpa [normBase,qi_cast] using sscale qi (sent (sur hx h0 h1))
theorem snormOpt {X:QBox}{x o:ℝ}{A:OB}(hx:X.Mem x)(h0:0≤X.lo)(h1:X.hi≤1)(ha:Sound A o):
  Sound (normOpt X A) (normCal x o):=by
  have p:=sphi hx h0 h1
  simpa only [normOpt,normCal,Rat.cast_div,Rat.cast_ofNat] using sadd (snormBase hx h0 h1)
    (smul (smul (sscale 2 sqLog) p) (sscale (58/100) (snn (ssub ha p))))
theorem snbox {X:QBox}{x:ℝ}(hx:X.Mem x)(h0:0≤X.lo)(h1:X.hi≤1):
  Sound (nbox X (regime x)) (normSq (regime x) x):=by
  cases e:regime x with
  | arc=>exact sqLog
  | base=>exact snormBase hx h0 h1
  | calibrated=>simpa [nbox,normSq] using snormOpt hx h0 h1 (sk 1)
  | linear=>
    have x0:0≤x:=(x_unit h0 h1 hx).1
    have mx:2*x^2≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr (regime_linear e).2) (show 0≤1/2+x by linarith)]
    have z:=sroot (smul (sent (sunit (sscale 2 (ssq (sv hx))) (by positivity) (by simpa using mx))) (sinv sL2))
    simpa [nbox,normSq,optLin,div_eq_mul_inv] using snormOpt hx h0 h1 z

def gaps(a b c d:OB):OB:=add (sq (sub a b)) (sq (sub c d))
def polarized(A B a b c d:OB):OB:=scale (1/2) (sub (add A B) (gaps a b c d))
theorem spolar {A B a b c d:OB}{x y s t u v:ℝ}(X:Sound A x)(Y:Sound B y)
    (ha:Sound a s)(hb:Sound b t)(hc:Sound c u)(hd:Sound d v):
    Sound (polarized A B a b c d) (1/2*((x+y)-((s-t)^2+(u-v)^2))):=by
  simpa [polarized,gaps] using sscale (1/2) (ssub (sadd X Y) (sadd (ssq (ssub ha hb)) (ssq (ssub hc hd))))

def joint (X Y:QBox)(j k:Regime):OB:=
  let f:=fbox X j;let g:=fbox Y k
  meet (unit (add (IBox.mul (v X) (v Y)) (IBox.mul f g)))
    (polarized (pbox X j) (pbox Y k) (v X) (v Y) f g)
theorem sjoint {X Y:QBox}{x y:ℝ}(hx:X.Mem x)(hy:Y.Mem y)(h0:0≤X.lo)(h1:X.hi≤1)(j0:0≤Y.lo)(j1:Y.hi≤1):
  Sound (joint X Y (regime x) (regime y)) (x*y+fArc x*fArc y):=by
  obtain ⟨x0,x1⟩:=x_unit h0 h1 hx; obtain ⟨y0,y1⟩:=x_unit j0 j1 hy
  have f:=sfbox hx;have g:=sfbox hy
  have U:=arc_joint_unit x0 x1 y0 y1
  apply smeet (sunit (sadd (smul (sv hx) (sv hy)) (smul f g)) U.1 U.2)
  convert spolar (spbox hx h0 h1) (spbox hy j0 j1) (sv hx) (sv hy) f g using 1; ring

def cost (X Y:QBox)(j k:Regime):OB:=
  let a:=ampBox X j;let b:=ampBox Y k
  let c:=root (dx X);let d:=root (dx Y)
  let U:=nbox X j;let V:=nbox Y k
  minBox (minBox (add (IBox.mul a b) (IBox.mul c d)) (IBox.mul (root U) (root V)))
    (polarized U V a b c d)
theorem scost {X Y:QBox}{x y:ℝ}(hx:X.Mem x)(hy:Y.Mem y)(h0:0≤X.lo)(h1:X.hi≤1)(j0:0≤Y.lo)(j1:Y.hi≤1)
    (wx:0≤W x)(wy:0≤W y):
  Sound (cost X Y (regime x) (regime y)) (amp x*amp y+sqrt (DX x)*sqrt (DX y)):=by
  obtain ⟨x0,x1⟩:=x_unit h0 h1 hx; obtain ⟨y0,y1⟩:=x_unit j0 j1 hy
  let a:=samp h0 h1 hx; let b:=samp j0 j1 hy
  let c:=sroot (sdx h0 h1 hx);let d:=sroot (sdx j0 j1 hy)
  have C:=smin (sadd (smul a b) (smul c d)) (smul (sroot (snbox hx h0 h1)) (sroot (snbox hy j0 j1)))
  rw [min_eq_left (dot_norm x0 x1 y0 y1 wx wy)] at C
  have polar:=spolar (snbox hx h0 h1) (snbox hy j0 j1) a b c d
  have id:1/2*(normSq (regime x) x+normSq (regime y) y-
          ((amp x-amp y)^2+(sqrt (DX x)-sqrt (DX y))^2))=amp x*amp y+sqrt (DX x)*sqrt (DX y):=by
    rw [←amp_sq x0 x1 wx,←amp_sq y0 y1 wy]
    nlinarith only [Real.sq_sqrt (DX_nonneg x0 x1),Real.sq_sqrt (DX_nonneg y0 y1)]
  rw [id] at polar
  simpa only [cost,min_self] using smin C polar

def arcTest(X Y:QBox)(j l:Regime):Bool:=posTest (sub (add (scale qi (ent (joint X Y j l))) (k (1/1250))) (cost X Y j l))
theorem arcTest_sound {X Y:QBox}{x y:ℝ}(hx:X.Mem x)(hy:Y.Mem y)
    (h0:0≤X.lo)(h1:X.hi≤1)(j0:0≤Y.lo)(j1:Y.hi≤1)(wx:0≤W x)(wy:0≤W y)
    (hc:arcTest X Y (regime x) (regime y)=true):
  entropyDefect x y + amp x*amp y≤q*binEntropy (x*y+fArc x*fArc y)+1/1250:=by
  have d:=scost hx hy h0 h1 j0 j1 wx wy
  have J:=sjoint hx hy h0 h1 j0 j1
  have U:=ssub (sadd (sscale qi (sent J)) (sk (1/1250))) d
  have B:=positive U hc
  rw [qi_cast] at B
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at B
  obtain ⟨x0,x1⟩:=x_unit h0 h1 hx;obtain ⟨y0,y1⟩:=x_unit j0 j1 hy
  linarith only [Dxy_bound x0 x1 y0 y1,B]

#print axioms arcTest_sound
end FranklRecovery.ArcBox
