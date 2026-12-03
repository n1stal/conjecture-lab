import FranklMaxHighVerified
open FranklEntropy
namespace FranklMaxCert.High
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000
open BoxExpr
/-- A single one-variable diagonal implies a genuine two-variable supporting
tangent of the entropy kernel. The off-diagonal inequality is not sampled. -/
theorem tangent_of_diagonal {a b:ℝ} (hL:∀x:ℝ,0≤x→x≤1→0≤(1-a)*x-b)
    (diag:∀x:ℝ,0≤x→x≤1→(a*x+b)*Real.binEntropy x≤Real.binEntropy (x^2)/2)
    {s t:ℝ} (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1):
    (a*t+b)*Real.binEntropy s+(a*s+b)*Real.binEntropy t≤Real.binEntropy (s*t):=by
  let L:ℝ→ℝ:=fun x=>(1-a)*x-b
  have je {x:ℝ} (h0:0≤x) (h1:x≤1):entropyJ x≤L x*Real.binEntropy x:=by
    have H:=diag x h0 h1
    rw [pow_two] at H
    unfold entropyJ L;linarith
  let X:=L t*Real.binEntropy s
  let Y:=L s*Real.binEntropy t
  have hx:0≤X:=mul_nonneg (hL t ht ht') (Real.binEntropy_nonneg hs hs')
  have hy:0≤Y:=mul_nonneg (hL s hs hs') (Real.binEntropy_nonneg ht ht')
  have js:=entropyJ_nonneg hs hs'
  have jt:=entropyJ_nonneg ht ht'
  have hp:entropyJ s*entropyJ t≤X*Y:=by
    calc _≤(L s*Real.binEntropy s)*(L t*Real.binEntropy t):=
              mul_le_mul (je hs hs') (je ht ht') jt (mul_nonneg (hL s hs hs') (Real.binEntropy_nonneg hs hs'))
         _=X*Y:=by dsimp [X,Y];ring
  have hsp:=Real.sqrt_le_sqrt hp
  rw [Real.sqrt_mul js,Real.sqrt_mul hx] at hsp
  have ham:2*Real.sqrt X*Real.sqrt Y≤X+Y:=by
    nlinarith only [sq_nonneg (Real.sqrt X-Real.sqrt Y),Real.sq_sqrt hx,Real.sq_sqrt hy]
  have hc:=entropyDefect_le hs hs' ht ht'
  unfold entropyDefect at hc
  dsimp [X,Y,L] at ham
  linarith

theorem high_status_tangent {s t:ℝ} (hs:0≤s) (hs':s≤1) (ht:0≤t) (ht':t≤1):
    ((46467/50000:ℝ)*t-183/2000)*Real.binEntropy s+
    ((46467/50000:ℝ)*s-183/2000)*Real.binEntropy t≤Real.binEntropy (s*t):=by
  simpa only [sub_eq_add_neg] using
    (tangent_of_diagonal (a:=46467/50000) (b:=-(183/2000)) (fun x hx _=>by linarith)
      (fun x h0 h1=>by simpa only [sub_eq_add_neg] using high_status_all h0 h1)
      hs hs' ht ht')

def lossCoeffE:BoxExpr:=.times (.lit (2*A)) (binE (.var 0))
def targetMeans:QBox:=⟨30839/50000,30841/50000⟩
def lossCheck:Bool:=match lossCoeffE.run (2^28) 6 (fun _=>targetMeans) with
  | none=>false | some v=>decide (v.hi≤31/25)
theorem lossCheck_verified:lossCheck=true:=by decide +kernel

/-- Simultaneously covers m=.61678 and m=.61682 and all intermediate means. -/
theorem smooth_status_loss {m:ℝ} (hl:(30839/50000:ℝ)≤m) (hu:m≤30841/50000):
    2*(46467/50000:ℝ)*Real.binEntropy m≤31/25:=by
  have hk:=lossCheck_verified
  cases hv:lossCoeffE.run (2^28) 6 (fun _=>targetMeans) with
  | none=>simp only [lossCheck,hv,reduceCtorEq] at hk
  | some v=>
    simp only [lossCheck,hv,decide_eq_true_eq] at hk
    have hm:targetMeans.Mem m:=by unfold targetMeans QBox.Mem;push_cast;exact ⟨hl,hu⟩
    have he:=run_sound (show 0<2^28 by decide) 6 (X:=fun _=>targetMeans) (x:=fun _=>m) (fun _=>hm) lossCoeffE v hv
    have hh:=he.2
    simp [lossCoeffE,binE_val,val,A] at hh
    have hi0:(v.hi:ℝ)≤((31/25:ℚ):ℝ):=Rat.cast_le.mpr hk
    have hvh:(v.hi:ℝ)≤31/25:=by push_cast at hi0;exact hi0
    linarith
#print axioms high_status_tangent
#print axioms smooth_status_loss
end FranklMaxCert.High
