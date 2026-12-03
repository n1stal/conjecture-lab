import FranklMaxKernelLogDeriv
import FranklMaxBernstein
namespace FranklMaxCert.Adaptive
open Reveal Psi
set_option maxHeartbeats 2500000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

noncomputable def r (t x y:ℝ):ℝ:=x*y*(1+t*(1-x)*(1-y))
noncomputable def rx (t x y:ℝ):ℝ:=y*(1+t*(1-2*x)*(1-y))
noncomputable def ry (t x y:ℝ):ℝ:=x*(1+t*(1-x)*(1-2*y))
noncomputable def rxy (t x y:ℝ):ℝ:=1+t*(1-2*x)*(1-2*y)
noncomputable def LY (t x y:ℝ):ℝ:=lamD (r t x y)*ry t x y
noncomputable def LXY (t x y:ℝ):ℝ:=
    lamDD (r t x y)*rx t x y*ry t x y+lamD (r t x y)*rxy t x y

theorem r_comm (t x y:ℝ):r t x y=r t y x:=by unfold r;ring
theorem r_self (t x:ℝ):r t x x=g t x:=by unfold r g;ring
theorem ry_swap (t x y:ℝ):ry t x y=rx t y x:=by unfold rx ry;ring
theorem gp_ry_self (t x:ℝ):gp t x=2*ry t x x:=by unfold gp ry;ring

theorem r_bounds {t x y:ℝ}(t0:0≤t)(t1:t≤1)(x0:0<x)(x1:x<1)(y0:0<y)(y1:y<1):
    0<r t x y ∧ r t x y<1:=by
  have hmx:0≤1-x:=by linarith
  have hmy:0≤1-y:=by linarith
  have yT:t*y≤1:=by nlinarith only [mul_le_mul t1 y1.le y0.le (show (0:ℝ)≤1 by norm_num)]
  have coef:t*y*(1-x)≤1:=(mul_le_mul yT (show 1-x≤1 by linarith) hmx zero_le_one).trans (by norm_num)
  have eq:x-r t x y=x*(1-y)*(1-t*y*(1-x)):=by unfold r;ring
  have up:r t x y≤x:=by linarith only [eq,mul_nonneg (mul_nonneg x0.le hmy) (sub_nonneg.mpr coef)]
  exact ⟨by unfold r;positivity,up.trans_lt x1⟩

theorem r_mono_left {t x y w:ℝ}(t0:0≤t)(t1:t≤1)(_hx:0≤x)(hw:w≤1)
    (xy:x≤w)(hy:0≤y)(hy1:y≤1):r t x y≤r t w y:=by
  have h0:0≤t*(1-y):=mul_nonneg t0 (sub_nonneg.mpr hy1)
  have h1:t*(1-y)≤1:=(mul_le_mul t1 (show 1-y≤1 by linarith) (sub_nonneg.mpr hy1) zero_le_one).trans (by norm_num)
  have h2:0≤1+t*(1-y)*(1-x-w):=by
    nlinarith only [h1,mul_nonneg h0 (show 0≤2-x-w by linarith)]
  have he:r t w y-r t x y=(w-x)*y*(1+t*(1-y)*(1-x-w)):=by unfold r;ring
  linarith only [he,mul_nonneg (mul_nonneg (sub_nonneg.mpr xy) hy) h2]

theorem g_mono {t x w:ℝ}(t0:0≤t)(t1:t≤1)(hx:0≤x)(hw:w≤1)(xy:x≤w):
    g t x≤g t w:=by
  rw [←r_self,←r_self]
  calc
    r t x x≤r t w x:=r_mono_left t0 t1 hx hw xy hx (xy.trans hw)
    _=r t x w:=r_comm .. 
    _≤r t w w:=r_mono_left t0 t1 hx hw xy (hx.trans xy) hw

theorem rx_nonneg {t x y:ℝ}(t0:0≤t)(t1:t≤1)(x1:x≤1)(y0:0≤y)(y1:y≤1):
    0≤rx t x y:=by
  have h0:0≤t*(1-y):=mul_nonneg t0 (sub_nonneg.mpr y1)
  have h1:t*(1-y)≤1:=(mul_le_mul t1 (show 1-y≤1 by linarith) (sub_nonneg.mpr y1) zero_le_one).trans (by norm_num)
  unfold rx;apply mul_nonneg y0
  nlinarith only [h1,mul_nonneg h0 (show 0≤2-2*x by linarith)]

theorem dxr (t x y:ℝ):HasDerivAt (fun a=>r t a y) (rx t x y) x:=by
  have hh:=((hasDerivAt_id x).mul_const y).mul (((((hasDerivAt_id x).const_sub 1).const_mul t).mul_const (1-y)).const_add 1)
  convert hh using 1 <;> first | rfl | simp [r,rx] <;> ring

theorem dyr (t x y:ℝ):HasDerivAt (r t x) (ry t x y) y:=by
  have hh:=dxr t y x
  rw [ry_swap]
  convert hh using 1
  funext a;exact r_comm ..

theorem dxry (t x y:ℝ):HasDerivAt (fun a=>ry t a y) (rxy t x y) x:=by
  have hh:=(hasDerivAt_id x).mul (((((hasDerivAt_id x).const_sub 1).const_mul t).mul_const (1-2*y)).const_add 1)
  convert hh using 1 <;> first | rfl | simp [ry,rxy] <;> ring

theorem dxLY {t x y:ℝ}(t0:0≤t)(t1:t≤1)(x0:0<x)(x1:x<1)(y0:0<y)(y1:y<1):
    HasDerivAt (fun a=>LY t a y) (LXY t x y) x:=by
  obtain ⟨z0,z1⟩:=r_bounds t0 t1 x0 x1 y0 y1
  have hh:HasDerivAt (fun a=>lamD (r t a y)) (lamDD (r t x y)*rx t x y) x:=by
    simpa only [Function.comp_def] using (dlamD (z:=r t x y) z0 z1).comp x (dxr t x y)
  exact hh.mul (dxry t x y)

/-- Algebraic form of the product-kernel Bernstein guard. -/
theorem bernstein_id (t x y:ℝ):
    rx t x y*ry t x y-rxy t x y*(r t x y*(1-r t x y))=
      x^2*y^2*kernelPoly t x y:=by unfold rx ry rxy r kernelPoly;ring

theorem mixed_nonpos {t x y:ℝ}(t0:0≤t)(t1:t≤1)(x0:0<x)(x1:x<1)(y0:0<y)(y1:y<1)
    (hz:r t x y≤1/2)(hpoly:0≤kernelPoly t x y):LXY t x y≤0:=by
  let z:=r t x y;let a:=rx t x y;let b:=ry t x y;let c:=rxy t x y
  obtain ⟨z0,z1⟩:=r_bounds t0 t1 x0 x1 y0 y1
  have hcurv:=low_log_deriv_bound z0 hz
  have hw:0<z*(1-z):=mul_pos z0 (sub_pos.mpr z1)
  have hLd:0≤lamD z:=div_nonneg (slope_low z0 hz) (Real.binEntropy_nonneg z0.le z1.le)
  have i0:0≤a:=rx_nonneg t0 t1 x1.le y0.le y1.le
  have i1:0≤b:=by dsimp [b];rw [ry_swap];exact rx_nonneg t0 t1 y1.le x0.le x1.le
  have he:c*(z*(1-z))≤a*b:=by
    have p:=bernstein_id t x y
    change a*b-c*(z*(1-z))=_ at p
    linarith only [p,mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg y)) hpoly]
  change lamDD z+lamD z/(z*(1-z))≤0 at hcurv
  have hg:=mul_nonpos_of_nonpos_of_nonneg hcurv hw.le
  rw [add_mul,div_mul_cancel₀ _ hw.ne'] at hg
  have a1:=mul_nonpos_of_nonpos_of_nonneg hg (mul_nonneg i0 i1)
  have a2:=mul_le_mul_of_nonneg_left he hLd
  change lamDD z*a*b+lamD z*c≤0
  by_contra h
  nlinarith only [a1,a2,mul_pos (lt_of_not_ge h) hw]

/-- Convenience real-MVT lemmas: only pointwise derivatives on the closed
interval are required, so they apply unchanged if the two endpoints coincide. -/
theorem compare_dec {a b:ℝ}{F F':ℝ→ℝ}(hab:a≤b)
    (hp:∀z∈Set.Icc a b,HasDerivAt F (F' z) z)(hg:∀z∈Set.Icc a b,F' z≤0):F b≤F a:=by
  have hm:AntitoneOn F (Set.Icc a b):=antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
    (fun z hz=>(hp z hz).continuousAt.continuousWithinAt)
    (fun z hz=>(hp z (interior_subset hz)).hasDerivWithinAt)
    (fun z hz=>hg z (interior_subset hz))
  exact hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

theorem compare_inc {a b:ℝ}{F F':ℝ→ℝ}(hab:a≤b)
    (hp:∀z∈Set.Icc a b,HasDerivAt F (F' z) z)(hg:∀z∈Set.Icc a b,0≤F' z):F a≤F b:=by
  have hm:MonotoneOn F (Set.Icc a b):=monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
    (fun z hz=>(hp z hz).continuousAt.continuousWithinAt)
    (fun z hz=>(hp z (interior_subset hz)).hasDerivWithinAt)
    (fun z hz=>hg z (interior_subset hz))
  exact hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

theorem moment_dec {a b:ℝ}(ha:0<a)(hb:b<1)(hab:a≤b):moment b≤moment a:=by
  exact compare_dec hab (fun z hz=>dMoment (ha.trans_le hz.1) (hz.2.trans_lt hb))
    (fun z hz=>dMoment_nonpos (ha.trans_le hz.1) (hz.2.trans_lt hb))

/-- Increasing prefactor in the high-g branch of the derivative comparison. -/
theorem ratio_inc {t x y:ℝ}(t0:0≤t)(t1:t≤1)(x0:0<x)(xy:x≤y)(y1:y<1):
    ry t x y/r t x y ≤ ry t y y/r t y y:=by
  have y0:=x0.trans_le xy
  have z0:=(r_bounds t0 t1 x0 (xy.trans_lt y1) y0 y1).1
  have zz:=(r_bounds t0 t1 y0 y1 y0 y1).1
  apply (div_le_div_iff₀ z0 zz).2
  have hi:ry t y y*r t x y-ry t x y*r t y y=x*t*y^3*(y-x):=by unfold r ry;ring
  linarith only [hi,mul_nonneg (show 0≤x*t*y^3 by positivity) (sub_nonneg.mpr xy)]

#print axioms mixed_nonpos
#print axioms moment_dec
end FranklMaxCert.Adaptive
