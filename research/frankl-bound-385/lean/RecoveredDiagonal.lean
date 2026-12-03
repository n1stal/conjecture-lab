import RecoveredEntropyRange
noncomputable section
open Real Set
namespace FranklRecovery.Scalar
open FranklEntropy
set_option linter.unusedSimpArgs false
/-- Algebraically exact removable-singularity form for the entropy diagonal. -/
def diagExpr(x:ℝ):ℝ:=(1-x)*((1+x)*log (1+x)+(1-x)*log (1-x))
def diagSlope(x:ℝ):ℝ:= -2*(x*log (1+x)+(1-x)*log (1-x))
theorem DX_expr {x:ℝ}(x0:0≤x)(x1:x≤1):DX x=diagExpr x:=by
  rcases x0.eq_or_lt with h|h
  · subst x;simp [DX,entropyDefect,diagExpr]
  rcases x1.eq_or_lt with k|k
  · subst x;simp [DX,entropyDefect,diagExpr]
  have one:0<1-x:=sub_pos.mpr k
  have two:0<1+x:=by linarith
  unfold DX entropyDefect Real.binEntropy diagExpr
  simp only [Real.log_inv,Real.log_mul h.ne' h.ne']
  rw [show 1-x*x=(1-x)*(1+x) by ring,Real.log_mul one.ne' two.ne']
  ring

theorem DX_nonneg {x:ℝ}(x0:0≤x)(x1:x≤1):0≤DX x:=by
  have J:=entropyJ_nonneg x0 x1
  unfold DX entropyDefect
  unfold entropyJ at J
  linarith
theorem DX_le_sq {x:ℝ}(x0:0≤x)(x1:x≤1):DX x≤x^2:=by
  rcases x0.eq_or_lt with h|h
  · subst x;simp [DX,entropyDefect]
  rcases x1.eq_or_lt with k|k
  · subst x;simp [DX,entropyDefect]
  have K:gramK x x≤1:=by
    refine hasSum_le (fun n=>?_) (gramTerm_hasSum h k h k) gramWt_hasSum
    have hn:0≤gramWt n:=by unfold gramWt;positivity
    have a:0≤1-x^(n+1):=sub_nonneg.mpr (pow_le_one₀ h.le k.le)
    have b:1-x^(n+1)≤1:=by linarith only [pow_nonneg h.le (n+1)]
    unfold gramTerm
    calc
      _≤gramWt n*1*1:=mul_le_mul (mul_le_mul_of_nonneg_left b hn) b a (by simpa using hn)
      _=gramWt n:=by ring
  rw [DX,entropyDefect_eq_gram h h]
  simpa [pow_two] using mul_le_mul_of_nonneg_left K (mul_nonneg h.le h.le)

theorem DX_le_at_one {x:ℝ}(x0:0≤x)(x1:x≤1):DX x≤2*log 2*(1-x):=by
  rw [DX_expr x0 x1]
  have a:0<1+x:=by linarith
  have b:1+x≤2:=by linarith
  have L:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  have Lx:Real.log (1+x)≤Real.log 2:=Real.log_le_log a b
  have u:=mul_le_mul_of_nonneg_left Lx a.le
  have v:=mul_le_mul_of_nonneg_right b L
  have w:Real.log (1-x)≤0:=Real.log_nonpos (sub_nonneg.mpr x1) (by linarith)
  have hw:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr x1) w
  unfold diagExpr
  rw [mul_comm (2*log 2)]
  exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr x1)

theorem diagExpr_deriv {x:ℝ}(hx:0<x)(hx':x<1): HasDerivAt diagExpr (diagSlope x) x:=by
  have v:0<1-x:=sub_pos.mpr hx'
  have u:0<1+x:=by linarith
  have a:HasDerivAt (fun z:ℝ=>1+z) 1 x:=by convert (hasDerivAt_id x).const_add 1 using 1; simp
  have b:HasDerivAt (fun z:ℝ=>1-z) (-1) x:=by convert (hasDerivAt_id x).const_sub 1 using 1; simp
  have h:=b.mul ((a.mul (a.log u.ne')).add (b.mul (b.log v.ne')))
  convert h using 1
  · rfl
  · unfold diagSlope
    dsimp
    field_simp [u.ne',v.ne']
    ring

theorem DX_deriv {x:ℝ}(hx:0<x)(hx':x<1):HasDerivAt DX (diagSlope x) x:=by
  apply (diagExpr_deriv hx hx').congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show x∈Ioo (0:ℝ) 1 from ⟨hx,hx'⟩)] with y hy
  exact DX_expr hy.1.le hy.2.le
theorem u_poly (x:ℝ):u x=x^2*(1+tau*(1-x)^2):=by simp [u,FranklMaxCert.Psi.g]
theorem u_deriv (x:ℝ) : HasDerivAt u (2*x*(1+tau*(1-x)*(1-2*x))) x:=by
  have a:=hasDerivAt_id x
  have b:=((hasDerivAt_const x (1:ℝ)).sub a).pow 2
  have h:=(a.pow 2).mul ((hasDerivAt_const x (1:ℝ)).add (b.const_mul tau))
  convert h using 1
  · funext y;exact u_poly y
  · dsimp;ring
theorem u_mono : MonotoneOn u (Icc (0:ℝ) 1):=by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro x _
    exact (u_deriv x).continuousAt.continuousWithinAt
  · intro x _
    exact (u_deriv x).differentiableAt.differentiableWithinAt
  · intro x hx
    have H: x∈Icc (0:ℝ) 1:=interior_subset hx
    rw [(u_deriv x).deriv]
    have b:(1-x)*(1-2*x)≥-1:=by
      nlinarith only [mul_nonneg (sub_nonneg.mpr H.2) (sub_nonneg.mpr H.2),H.1,H.2]
    have c:=mul_le_mul_of_nonneg_left b tau_guard.nonneg
    have d:=tau_guard.le_one
    exact mul_nonneg (by linarith [H.1]) (by linarith)
theorem W_deriv {x:ℝ}(hx:0<x)(hx':x<1):
    HasDerivAt W (q*((Real.log (1-u x)-Real.log (u x))*
      (2*x*(1+tau*(1-x)*(1-2*x))))-diagSlope x) x:=by
  obtain ⟨h0,h1,_⟩:=FranklMaxCert.Psi.g_bounds tau_guard.nonneg tau_guard.le_one hx hx'
  have hb:=Real.hasDerivAt_binEntropy (p:=u x) h0.ne' h1.ne
  have h:=((hb.comp x (u_deriv x)).const_mul q).sub (DX_deriv hx hx')
  exact h

#print axioms DX_expr
#print axioms DX_le_sq
#print axioms DX_le_at_one
#print axioms DX_deriv
#print axioms u_mono
#print axioms W_deriv
end FranklRecovery.Scalar
