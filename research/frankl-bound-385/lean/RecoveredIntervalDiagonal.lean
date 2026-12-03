import RecoveredIntervalBasic
noncomputable section
open Real Set FranklMaxCert
namespace FranklRecovery.IBox
open QBox Bounds Scalar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
def qi:ℚ:=23423/100000
def ti:ℚ:=198629907/400000000
theorem qi_cast :(qi:ℝ)=q:=by norm_num [qi,q]
theorem ti_cast :(ti:ℝ)=tau:=by norm_num [ti,tau]
def mid (X:QBox):ℚ:=(X.lo+X.hi)/2
theorem mid_in {X:QBox}{x:ℝ}(hx:X.Mem x):X.Mem (mid X:ℝ):=by
  have h: (X.lo:ℝ)≤X.hi:=hx.1.trans hx.2
  unfold mid Mem;push_cast;constructor <;> linarith
theorem x_unit {X:QBox}{x:ℝ}(x0:0≤X.lo)(x1:X.hi≤1)(hx:X.Mem x):0≤x ∧ x≤1:=
  ⟨le_trans (by exact_mod_cast x0) hx.1, le_trans hx.2 (by exact_mod_cast x1)⟩
def dxCrude (X:QBox):QBox:=⟨0,min (X.hi^2) (2*(69314718055994530942/10^20)*(1-X.lo))⟩
theorem dx_crude {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x):Sound (v (dxCrude X)) (DX x):=by
  have ⟨x0,x1⟩:=x_unit h0 h1 hx
  have ds:=DX_le_sq x0 x1
  have endp:=DX_le_at_one x0 x1
  have L:=FranklMaxCert.log_two_20digits.2
  have H0:=Real.log_nonneg (show 1≤(2:ℝ) by norm_num)
  apply sv
  unfold dxCrude Mem
  push_cast
  refine ⟨DX_nonneg x0 x1,le_min ?_ ?_⟩
  · nlinarith only [ds,mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg x0 (x0.trans hx.2))]
  · exact endp.trans (mul_le_mul (by linarith only [L]) (by linarith only [hx.1]) (sub_nonneg.mpr x1) (by positivity))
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

/-- Convex-hull form of the mean value theorem; endpoints and the center
are allowed to coincide. Does not use an invalid estimate at a singular endpoint. -/
theorem point_mvt {f f':ℝ→ℝ}{X:QBox}{x z:ℝ}(hx:X.Mem x)(hz:X.Mem z)
    (hf:∀y,X.Mem y→HasDerivAt f (f' y) y):
    ∃c,X.Mem c ∧ f x=f z+(x-z)*f' c:=by
  have step:∀a b:ℝ,X.Mem a→X.Mem b→a<b→
      ∃c,X.Mem c ∧ f b-f a=(b-a)*f' c:=by
    intro a b ha hb hab
    have inner:∀y∈Icc a b,X.Mem y:=fun y hy=>⟨ha.1.trans hy.1,hy.2.trans hb.2⟩
    obtain ⟨c,hc,eq⟩:=exists_hasDerivAt_eq_slope f f' hab
      (fun y hy=>(hf y (inner y hy)).continuousAt.continuousWithinAt)
      (fun y hy=>hf y (inner y ⟨hy.1.le,hy.2.le⟩))
    exact ⟨c,inner c ⟨hc.1.le,hc.2.le⟩, by
      have e:=(eq_div_iff (sub_ne_zero.mpr hab.ne')).mp eq;linarith only [e]⟩
  rcases lt_trichotomy x z with a|a|a
  · obtain ⟨c,hc,e⟩:=step x z hx hz a
    exact ⟨c,hc,by linear_combination -e⟩
  · subst x;exact ⟨z,hz,by ring⟩
  · obtain ⟨c,hc,e⟩:=step z x hz hx a
    exact ⟨c,hc,by linear_combination e⟩
def mv (X:QBox)(center slope:OB):OB:=add center (mul (sub (v X) (k (mid X))) slope)
theorem mvs {f f':ℝ→ℝ}{X:QBox}{x:ℝ}{v0 dv:OB}
    (hx:X.Mem x)(hf:∀y,X.Mem y→HasDerivAt f (f' y) y)
    (c:Sound v0 (f (mid X)))(d:∀y,X.Mem y→Sound dv (f' y)):
    Sound (mv X v0 dv) (f x):=by
  obtain ⟨a,ha,e⟩:=point_mvt hx (mid_in hx) hf
  rw [e]
  exact sadd c (smul (ssub (sv hx) (sk _)) (d _ ha))
def interior (X:QBox):Bool:=decide (0<X.lo ∧ X.hi<1)
theorem inner_of {X:QBox}{x:ℝ}(h:interior X)(hx:X.Mem x):0<x ∧ x<1:=by
  have hh:0<X.lo ∧ X.hi<1:=of_decide_eq_true h
  exact ⟨lt_of_lt_of_le (by exact_mod_cast hh.1) hx.1,lt_of_le_of_lt hx.2 (by exact_mod_cast hh.2)⟩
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

def urSlope (X:QBox):OB:=
  let x:=v X
  mul (scale 2 x) (add (k 1) (mul (mul (k ti) (sub (k 1) x)) (sub (k 1) (scale 2 x))))
theorem uslope {X:QBox}{x:ℝ}(hx:X.Mem x):Sound (urSlope X) (2*x*(1+tau*(1-x)*(1-2*x))):=by
  let s:=sv hx
  simpa [urSlope,ti_cast] using smul (sscale 2 s) (sadd (sk 1) (smul (smul (sk ti) (ssub (sk 1) s)) (ssub (sk 1) (sscale 2 s))))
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

#print axioms point_mvt
#print axioms sdx
#print axioms swRaw
end FranklRecovery.IBox
