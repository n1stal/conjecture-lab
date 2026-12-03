import RecoveredClosedTail
import RecoveredNativeProtocol
open Real FranklEntropy
open scoped BigOperators
noncomputable section
namespace FranklRecovery.Features
open Scalar Native Verified
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000

/-- The uncoupled defect by itself is even bounded by the all-baseline offer.
Uses the exact scalar (not the core-only approximate arc). -/
theorem native_base_dom (s t:ℝ)(s0:0≤s)(s1:s≤1)(t0:0≤t)(t1:t≤1):
    entropyDefect s t≤q*binEntropy (adaptiveZero DBase s t):=by
  have Q0:0≤Q:=mul_nonneg q_pos.le (log_nonneg (by norm_num))
  have H(x:ℝ)(x0:0≤x)(x1:x≤1):sqrt (DX x)≤sqrt Q*ph x:=by
    have eq:Q*ph x^2=q*binEntropy (u x):=by
      rw [ph_sq x0 x1];unfold Q;field_simp
    have w:=nonnegative_W x x0 x1
    unfold W at w
    have di:DX x≤Q*ph x^2:=by linarith only [w,eq]
    have h:=sqrt_le_sqrt di
    rwa [sqrt_mul Q0,sqrt_sq (ph_unit x0 x1).1] at h
  have ineq:=(Dxy_bound s0 s1 t0 t1).trans
    (mul_le_mul (H s s0 s1) (H t t0 t1) (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) (ph_unit s0 s1).1))
  have sq:sqrt Q*ph s*(sqrt Q*ph t)=Q*ph s*ph t:=by
    linear_combination (ph s*ph t)*(sq_sqrt Q0)
  rw [sq] at ineq
  exact ineq.trans (baseline s t s0 s1 t0 t1)

theorem sum_zero_perms (F:Equiv.Perm (Fin 0)→ℝ):
    (∑σ,F σ)=F (Equiv.refl _):=by
  have e:∀σ:Equiv.Perm (Fin 0),σ=Equiv.refl _:=fun _=>Subsingleton.elim _ _
  calc
    _=∑ _σ:Equiv.Perm (Fin 0),F (Equiv.refl _):=Finset.sum_congr rfl (fun σ _=>congrArg F (e σ))
    _=_:=by simp [Fintype.card_perm]


#print axioms native_base_dom
end FranklRecovery.Features
