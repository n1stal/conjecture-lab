import FranklMaxKernelGeometry
import EntropyAdaptiveLowerWF

namespace FranklMaxCert.Adaptive
open Reveal Psi FranklEntropy
set_option maxHeartbeats 2900000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

structure Guard (t:ℝ) : Prop where
  nonneg : 0≤t
  le_one : t≤1
  cutoff : ∃ c:ℝ,0≤c ∧ c≤1 ∧ 1/2<g t c ∧
    ∀{u v:ℝ},0≤u→u≤c→0≤v→v≤c→0≤kernelPoly t u v

theorem LY_comp {t x y:ℝ}(hh:Guard t)(x0:0<x)(xy:x≤y)(y1:y<1):
    LY t y y ≤ LY t x y:=by
  have t0:=hh.nonneg
  have t1:=hh.le_one
  have y0:=x0.trans_le xy
  have x1:=xy.trans_lt y1
  have cmp:r t x y≤r t y y:=r_mono_left t0 t1 x0.le y1.le xy y0.le y1.le
  by_cases lo:g t y≤1/2
  · obtain ⟨c,c0,c1,cg,k⟩:=hh.cutoff
    have yc:y≤c:=by
      by_contra h
      have hcomp:=g_mono t0 t1 c0 y1.le (le_of_lt (lt_of_not_ge h))
      linarith only [cg,lo,hcomp]
    apply compare_dec (F':=fun z=>LXY t z y) xy
      (fun z hz=>dxLY t0 t1 (x0.trans_le hz.1) (hz.2.trans_lt y1) y0 y1)
    intro z hz
    have z0:=x0.trans_le hz.1
    apply mixed_nonpos t0 t1 z0 (hz.2.trans_lt y1) y0 y1 _ (k z0.le (hz.2.trans yc) y0.le yc)
    calc
      r t z y≤r t y y:=r_mono_left t0 t1 z0.le y1.le hz.2 y0.le y1.le
      _=g t y:=r_self ..
      _≤1/2:=lo
  · have gm:r t y y≥1/2:=by rw [r_self];linarith
    have b0:=(r_bounds t0 t1 y0 y1 y0 y1).1
    have b1:=(r_bounds t0 t1 y0 y1 y0 y1).2
    have a0:=(r_bounds t0 t1 x0 x1 y0 y1).1
    have mo:=moment_dec a0 b1 cmp
    have mneg:moment (r t y y)≤0:=mul_nonpos_of_nonneg_of_nonpos b0.le
      (div_nonpos_of_nonpos_of_nonneg (slope_high gm b1) (Real.binEntropy_nonneg b0.le b1.le))
    have af:0≤ry t x y/r t x y:=by
      apply div_nonneg _ a0.le
      rw [ry_swap]
      exact rx_nonneg t0 t1 y1.le x0.le x1.le
    have ratio:=ratio_inc t0 t1 x0 xy y1
    have id1:LY t y y=moment (r t y y)*(ry t y y/r t y y):=by unfold LY moment;field_simp [b0.ne']
    have id2:LY t x y=moment (r t x y)*(ry t x y/r t x y):=by unfold LY moment;field_simp [a0.ne']
    rw [id1,id2]
    exact (mul_le_mul_of_nonpos_left ratio mneg).trans (mul_le_mul_of_nonneg_right mo af)

noncomputable def gap (t x y:ℝ):ℝ:=
    2*Real.log (Real.binEntropy (r t x y))-Real.log (Real.binEntropy (g t x))-Real.log (Real.binEntropy (g t y))

theorem slopeLog (z:ℝ)(h0:0<z)(h1:z<1):HasDerivAt (fun u=>Real.log (Real.binEntropy u)) (lamD z) z:=
    (hder h0 h1).log (Real.binEntropy_pos h0 h1).ne'

theorem dGap {t x y:ℝ}(t0:0≤t)(t1:t≤1)(x0:0<x)(x1:x<1)(y0:0<y)(y1:y<1):
    HasDerivAt (gap t x) (2*(LY t x y-LY t y y)) y:=by
  obtain ⟨a0,a1⟩:=r_bounds t0 t1 x0 x1 y0 y1
  obtain ⟨b0,b1,_⟩:=g_bounds t0 t1 y0 y1
  have ha:=((slopeLog _ a0 a1).comp y (dyr t x y)).const_mul 2
  have hb:HasDerivAt (fun v=>Real.log (Real.binEntropy (g t v))) (lamD (g t y)*gp t y) y:=
    (slopeLog _ b0 b1).comp y (dg t y)
  convert (ha.sub_const (Real.log (Real.binEntropy (g t x)))).sub hb using 1 <;> first | rfl | skip
  unfold LY
  rw [r_self,gp_ry_self]
  ring

theorem kernel_interior {t x y:ℝ}(hg:Guard t)(x0:0<x)(xy:x≤y)(y1:y<1):
    psi t x*psi t y≤Real.binEntropy (r t x y):=by
  have x1:=xy.trans_lt y1
  have y0:=x0.trans_le xy
  have co:=compare_inc xy
    (fun z (hz:z∈Set.Icc x y)=>dGap hg.nonneg hg.le_one x0 x1 (x0.trans_le hz.1) (hz.2.trans_lt y1))
    (fun z (hz:z∈Set.Icc x y)=>mul_nonneg zero_le_two (sub_nonneg.mpr (LY_comp hg x0 hz.1 (hz.2.trans_lt y1))))
  have he:gap t x x=0:=by unfold gap;rw [r_self];ring
  rw [he] at co
  obtain ⟨zx0,zx1,_⟩:=g_bounds hg.nonneg hg.le_one x0 x1
  obtain ⟨zy0,zy1,_⟩:=g_bounds hg.nonneg hg.le_one y0 y1
  obtain ⟨rr0,rr1⟩:=r_bounds hg.nonneg hg.le_one x0 x1 y0 y1
  have hx:=Real.binEntropy_pos zx0 zx1
  have hy:=Real.binEntropy_pos zy0 zy1
  have hr:=Real.binEntropy_pos rr0 rr1
  unfold gap at co
  have hl:Real.log (Real.binEntropy (g t x)*Real.binEntropy (g t y))≤
      Real.log ((Real.binEntropy (r t x y))^2):=by
    rw [Real.log_mul hx.ne' hy.ne',Real.log_pow];norm_num;linarith only [co]
  have hh:= (Real.log_le_log_iff (mul_pos hx hy) (sq_pos_of_pos hr)).mp hl
  have hs:=Real.sqrt_le_sqrt hh
  rw [Real.sqrt_mul hx.le,Real.sqrt_sq hr.le] at hs
  exact hs

theorem kernel_ordered {t x y:ℝ}(hg:Guard t)(x0:0≤x)(xy:x≤y)(y1:y≤1):
    psi t x*psi t y≤Real.binEntropy (r t x y):=by
  rcases x0.eq_or_lt with hh|hx
  · subst x;simp [psi,g,r]
  rcases y1.eq_or_lt with hh|hy
  · subst y;simpa [psi,g,r] using Real.binEntropy_nonneg hx.le xy
  exact kernel_interior hg hx xy hy

theorem kernel {t x y:ℝ}(hg:Guard t)(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1):
    psi t x*psi t y≤Real.binEntropy (r t x y):=by
  rcases le_total x y with xy|yx
  · exact kernel_ordered hg x0 xy y1
  · rw [mul_comm,r_comm]
    exact kernel_ordered hg y0 yx x1

noncomputable def perturb (t:ℝ)(_t0:0≤t)(t1:t≤1):Perturbation where
  f:=fun s=>s*(1-s)*Real.sqrt t
  nonneg:=fun s hs hs'=>mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hs')) (Real.sqrt_nonneg _)
  le_self:=by
    intro x x0 x1
    have rt:Real.sqrt t≤1:=(Real.sqrt_le_one).2 t1
    have h:(1-x)*Real.sqrt t ≤1:=(mul_le_mul (show 1-x≤1 by linarith) rt (Real.sqrt_nonneg _) zero_le_one).trans (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_left h x0]
  le_compl:=by
    intro x x0 x1
    have rt:Real.sqrt t≤1:=(Real.sqrt_le_one).2 t1
    have h:x*Real.sqrt t ≤1:=(mul_le_mul x1 rt (Real.sqrt_nonneg _) zero_le_one).trans (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr x1)]

theorem adaptive_eq {t:ℝ}(t0:0≤t)(t1:t≤1)(x y:ℝ):adaptiveZero (perturb t t0 t1) x y=r t x y:=by
  unfold adaptiveZero perturb r
  have h:=Real.sq_sqrt t0
  simp only
  calc
    _=x*y+x*y*(1-x)*(1-y)*(Real.sqrt t)^2:=by ring
    _=_:=by rw [h];ring

theorem actual_kernel {t:ℝ}(hh:Guard t){x y:ℝ}(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1):
    psi t x*psi t y≤Real.binEntropy (adaptiveZero (perturb t hh.nonneg hh.le_one) x y):=by
  rw [adaptive_eq]
  exact kernel hh x0 x1 y0 y1
#print axioms actual_kernel
end FranklMaxCert.Adaptive
