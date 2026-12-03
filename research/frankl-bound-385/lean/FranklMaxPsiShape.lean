import FranklMaxRevealAnalytic
open FranklEntropy
namespace FranklMaxCert.Psi

open Reveal
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

noncomputable def g (t x:ℝ):ℝ:=x^2*(1+t*(1-x)^2)
noncomputable def gp (t x:ℝ):ℝ:=2*x*(1+t*(1-x)*(1-2*x))
noncomputable def gpp (t x:ℝ):ℝ:=2+t*(2-12*x+12*x^2)
noncomputable def psi (t x:ℝ):ℝ:=Real.sqrt (Real.binEntropy (g t x))
noncomputable def psip (t x:ℝ):ℝ:=slp (g t x)*gp t x/(2*psi t x)

theorem g_bounds {t x:ℝ}(t0:0≤t)(t1:t≤1)(x0:0<x)(x1:x<1):
    0<g t x ∧ g t x<1 ∧ x^2≤g t x ∧ 0≤gpp t x ∧ gpp t x≤4:=by
  have hm:0≤1-x:=by linarith
  have hmx:x*(1-x)≤1:=(mul_le_mul x1.le (show 1-x≤1 by linarith) hm zero_le_one).trans (by norm_num)
  have mix:t*(x*(1-x))≤1:=(mul_le_mul t1 hmx (mul_nonneg x0.le hm) zero_le_one).trans (by norm_num)
  have hf:x-g t x=x*(1-x)*(1-t*(x*(1-x))):=by unfold g;ring
  have hle:g t x≤x:=by linarith only [hf,mul_nonneg (mul_nonneg x0.le hm) (sub_nonneg.mpr mix)]
  have hql:x^2≤g t x:=by unfold g;nlinarith only [mul_nonneg (sq_nonneg x) (mul_nonneg t0 (sq_nonneg (1-x)))]
  refine ⟨(sq_pos_of_pos x0).trans_le hql, hle.trans_lt x1,hql,?_,?_⟩
  · have hge:0≤t*(12*(x-1/2)^2):=by positivity
    unfold gpp; nlinarith only [hge,t1]
  · unfold gpp
    nlinarith only [mul_nonneg t0 (mul_nonneg x0.le hm),t1]

theorem small_curvature {t x:ℝ}(t0:0≤t)(x0:0≤x)(xu:x≤2/3):
    2*g t x*gpp t x≤(gp t x)^2:=by
  have he:(gp t x)^2-2*g t x*gpp t x=
      4*t*x^3*((2-3*x)+2*t*(1-x)^3):=by unfold gp g gpp;ring
  have ha:0≤2-3*x:=by linarith
  have hb:0≤1-x:=by linarith
  have hc:0≤2*t*(1-x)^3:=by positivity
  linarith only [he,mul_nonneg (show 0≤4*t*x^3 by positivity) (add_nonneg ha hc)]

theorem large_gp {t x:ℝ}(_t0:0≤t)(t1:t≤1)(hx:2/3≤x)(x1:x≤1):
    8/9 ≤ gp t x := by
  have a0:0≤1-x:=by linarith
  have a1:1-x≤1/3:=by linarith
  have b0:0≤2*x-1:=by linarith
  have b1:2*x-1≤1:=by linarith
  have twice:0≤(1-x)*(2*x-1):=mul_nonneg a0 b0
  have h1:=mul_le_mul a1 b1 b0 (show (0:ℝ)≤1/3 by norm_num)
  have h:=mul_le_mul_of_nonneg_right t1 twice
  have hh:2/3≤1+t*(1-x)*(1-2*x):=by nlinarith only [h,h1]
  have hh0:0≤2*x:=by linarith
  have hl:2*x*(2/3)≤gp t x:=by unfold gp;exact mul_le_mul_of_nonneg_left hh hh0
  linarith

theorem dg (t x:ℝ):HasDerivAt (g t) (gp t x) x:=by
  have h:=((hasDerivAt_id x).pow 2).mul (((((hasDerivAt_id x).const_sub 1).pow 2).const_mul t).const_add 1)
  convert h using 1 <;> first | rfl | simp [g,gp] <;> ring

theorem dgp (t x:ℝ):HasDerivAt (gp t) (gpp t x) x:=by
  have h:=((hasDerivAt_id x).const_mul 2).mul
    (((((hasDerivAt_id x).const_sub 1).const_mul t).mul (((hasDerivAt_id x).const_mul 2).const_sub 1)).const_add 1)
  convert h using 1 <;> first | rfl | simp [gp,gpp] <;> ring

theorem tangent_identity {z:ℝ}(_h0:0<z)(_h1:z<1):
    Real.binEntropy z-z*slp z= -Real.log (1-z):=by
  unfold Real.binEntropy slp
  simp only [Real.log_inv]
  ring

theorem entropy_scalar {z:ℝ}(z0:0<z)(z1:z<1)(l0:0≤slp z):
    (1-z)*slp z*Real.binEntropy z ≤ 2*Real.binEntropy z+z*(1-z)*(slp z)^2 :=by
  have h0:0≤Real.binEntropy z:=Real.binEntropy_nonneg z0.le z1.le
  have hm:0<1-z:=by linarith
  have hn:Real.log (1-z)≤0:=Real.log_nonpos hm.le (by linarith)
  have ht:=tangent_identity z0 z1
  have hp:0<(1-z)⁻¹:=inv_pos.mpr hm
  have hneg:=Real.log_le_sub_one_of_pos hp
  rw [Real.log_inv] at hneg
  have hmul:=mul_le_mul_of_nonneg_left hneg hm.le
  have hi:(1-z)*(1-z)⁻¹=1:=mul_inv_cancel₀ hm.ne'
  have hmi: (1-z)*(-Real.log (1-z))≤z:=by nlinarith only [hmul,hi]
  have hmi':(1-z)*(Real.binEntropy z-z*slp z)≤z:=by rwa [ht]
  have hU: z*slp z≤Real.binEntropy z:=by linarith only [ht,hn]
  nlinarith only [mul_le_mul_of_nonneg_right hmi' l0,hU,h0]

theorem slope_large {z:ℝ}(z0:0<z)(z1:z<1)(zlo:4/9≤z):
    slp z≤1/4:=by
  have hm:0<1-z:=by linarith
  have he:slp z=Real.log ((1-z)/z):=by unfold slp;rw [Real.log_div hm.ne' z0.ne']
  have hrat:(1-z)/z≤5/4:=(div_le_iff₀ z0).2 (by linarith)
  rw [he]
  linarith only [Real.log_le_sub_one_of_pos (div_pos hm z0),hrat]

/-- Denominator-free upper bound on the second derivative numerator of the
square-root entropy. A direct elementary tail bound removes the auxiliary
floating point/interval check at 2/3 used in the original argument. -/
theorem curvature_sign {t x:ℝ}(t0:0≤t)(t1:t≤1)(x0:0<x)(x1:x<1):
    let z:=g t x; let U:=Real.binEntropy z; let L:=slp z; let p:=gp t x; let q:=gpp t x
    2*U*(z*(1-z)*L*q-p^2) - z*(1-z)*(L*p)^2 ≤ 0 := by
  dsimp
  obtain ⟨z0,z1,hgx,q0,q4⟩:=g_bounds t0 t1 x0 x1
  let z:=g t x; let U:=Real.binEntropy z; let L:=slp z; let p:=gp t x; let q:=gpp t x
  change 2*U*(z*(1-z)*L*q-p^2)-z*(1-z)*(L*p)^2≤0
  have U0:0≤U:=Real.binEntropy_nonneg z0.le z1.le
  have w0:0≤z*(1-z):=mul_nonneg z0.le (sub_nonneg.mpr z1.le)
  have w4:z*(1-z)≤1/4:=by nlinarith only [sq_nonneg (z-1/2)]
  have sqL:=mul_nonneg w0 (sq_nonneg (L*p))
  rcases le_total L 0 with hL|hL
  · have hn:z*(1-z)*L*q≤0:=mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos w0 hL) q0
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*U) (sub_nonpos.mpr (hn.trans (sq_nonneg p)))).trans sqL)
  rcases le_total x (2/3) with hx|hx
  · have hgeo:2*z*q≤p^2:=small_curvature t0 x0.le hx
    have nons:0≤(1-z)*L*U:=mul_nonneg (mul_nonneg (sub_nonneg.mpr z1.le) hL) U0
    have hh: (1-z)*L*U≤2*U+z*(1-z)*L^2:=entropy_scalar z0 z1 hL
    nlinarith only [mul_le_mul_of_nonneg_right hgeo nons,mul_le_mul_of_nonneg_right hh (sq_nonneg p)]
  · have zlo:4/9≤z:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0≤x+2/3 by linarith),hgx]
    have ll:L≤1/4:=slope_large z0 z1 zlo
    have pp:8/9≤p:=large_gp t0 t1 hx x1.le
    have p2:1/4≤p^2:=by nlinarith only [mul_nonneg (show 0≤p-8/9 by linarith) (show 0≤p+8/9 by linarith)]
    have wL:=mul_le_mul w4 ll hL (show (0:ℝ)≤1/4 by norm_num)
    have wQ:=mul_le_mul wL q4 q0 (by norm_num)
    have neg:z*(1-z)*L*q-p^2≤0:=by linarith only [wQ,p2]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*U) neg).trans sqL)

#print axioms curvature_sign
end FranklMaxCert.Psi
