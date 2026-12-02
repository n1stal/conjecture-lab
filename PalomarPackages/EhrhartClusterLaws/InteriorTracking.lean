module
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Tactic.Linarith
@[expose] public section
set_option linter.unusedSimpArgs false
open Set Metric
namespace EhrhartCluster
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Inner mass cannot disappear from a moving convex section: if every point
in a ball of radius 2ε is ε-close to a closed convex set, its center lies in that set. -/
theorem ball_tracking_center (C:Set E)(cc:Convex ℝ C)(cl:IsClosed C)(y:E)(ε:ℝ)(he:0<ε)
    (track:∀x∈closedBall y (2*ε),∃z∈C,dist x z≤ε):y∈C:=by
  by_contra hn
  obtain ⟨f,t,ft,tf⟩:=geometric_hahn_banach_closed_point cc cl hn
  have B(v:E)(hv:‖v‖≤1):f v≤‖f‖/2:=by
    let x:=y+(2*ε) • v
    have mem:x∈closedBall y (2*ε):=by
      change dist (y+(2*ε) • v) y≤2*ε
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith)]
      nlinarith [mul_nonneg he.le (sub_nonneg.mpr hv)]
    obtain ⟨z,hz,ds⟩:=track x mem
    have E1:f x-f z≤‖f‖*ε:=calc
      _≤‖f (x-z)‖:=by rw [map_sub,Real.norm_eq_abs];exact le_abs_self _
      _≤‖f‖*‖x-z‖:=f.le_opNorm _
      _≤‖f‖*ε:=mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using ds) (norm_nonneg _)
    have X:f x=f y+(2*ε)*f v:=by simp [x]
    have w:(2*ε)*f v≤ε*‖f‖:=by linarith [ft z hz,X]
    by_contra! h
    nlinarith only [w,mul_pos he (sub_pos.mpr h)]
  have U(v:E):‖f v‖≤(‖f‖/2)*‖v‖:=by
    by_cases h:v=0
    · simp [h]
    have p:0<‖v‖:=norm_pos_iff.mpr h
    let u:E:=‖v‖⁻¹ • v
    have n:‖u‖=1:=by simp [u,norm_smul,p.ne',Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
    have b:=B u n.le
    have b':=B (-u) (by rw [norm_neg];exact n.le)
    rw [map_neg] at b'
    have M:|f u|≤‖f‖/2:=abs_le.mpr ⟨by linarith,b⟩
    rw [show f u=(f v)/‖v‖ by simp [u,div_eq_inv_mul],abs_div,abs_of_pos p] at M
    simpa [Real.norm_eq_abs] using (div_le_iff₀ p).mp M
  have N:=f.opNorm_le_bound (show 0≤‖f‖/2 by positivity) U
  have zf:f=0:=norm_eq_zero.mp (by linarith [norm_nonneg f])
  obtain ⟨z,hz,_⟩:=track y (mem_closedBall_self (by linarith))
  simpa [zf] using (ft z hz).trans tf
#print axioms ball_tracking_center
end EhrhartCluster
